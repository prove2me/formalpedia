-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_fixed_half_band_10_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:48:39.662072+00:00
-- url     : https://prove2.me/submissions/49622f92-23ae-495e-b714-65f707888dbd

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2100000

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

theorem hasDerivAt_momentRaySlope {ι : Type*} [Fintype ι] {q : ℝ}
    (w x y : ι → ℝ) {t : ℝ} (hne : ∀ i,x i+t*y i≠0) :
    HasDerivAt (momentRaySlope q w x y) (q*(q-1)*momentRayCurvature q w x y t) t := by
  have H (i : ι) :
      HasDerivAt (fun d : ℝ => w i*(q*signedMoment q (x i+d*y i)*y i))
        (q*(q-1)*(w i*|x i+t*y i|^(q-2)*(y i)^2)) t := by
    have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
    have J := ((((hasDerivAt_signedMoment_away q (hne i)).comp t ha).const_mul q).mul_const (y i)).const_mul (w i)
    convert J using 1 <;> first | rfl | ring
  unfold momentRaySlope momentRayCurvature
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)

theorem momentRay_deficit_taylor {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*B/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  refine taylor_lower_of_derivatives
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (ddf:=fun t => q*(q-1)*momentRayCurvature q a x y t-q*(q-1)*momentRayCurvature q w v z t)
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) ?_
  intro t ht
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (hcurv t ht) (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le))

theorem momentRay_deficit_taylor_linear {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B E : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B-E*t≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*(B-E/3)/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  let C := q*(q-1)
  have hC : 0≤C := mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)
  have lower (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      C*B-(C*E)*t≤C*momentRayCurvature q a x y t-C*momentRayCurvature q w v z t := by
    have H := mul_le_mul_of_nonneg_left (hcurv t ht) hC
    linarith only [H]
  have H := taylor_lower_of_linear_curvature
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) lower
  simp only [C,Pi.sub_apply] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

def CornerChart.diag (f : CornerChart) (i : Fin 4) : ℚ := f.offsets i+f.horizontal i+f.vertical i

def CornerChart.diagonalLower (f : CornerChart) (d : ℚ) (i : Fin 4) : ℚ :=
  1-d*(max 0 (f.diag i*f.horizontal i)+max 0 (f.diag i*f.vertical i))

def CornerChart.diagonalGram (f : CornerChart) (p : CornerProfile) (d : ℚ) (s t : Fin 4 → ℚ) : ℚ :=
  ∑ i, (p.weight i/f.diagonalLower d i)*s i*t i

def CornerChart.diagonalMatrix (f : CornerChart) (p : CornerProfile) (d : ℚ) : ℚ × ℚ × ℚ :=
  ⟨p.horizontal-f.diagonalGram p d f.horizontal f.horizontal,
   -f.diagonalGram p d f.horizontal f.vertical,
   p.vertical-f.diagonalGram p d f.vertical f.vertical⟩

def CornerChart.DiagonalValid (f : CornerChart) (p : CornerProfile) (d : ℚ) : Prop :=
  let M := f.diagonalMatrix p d
  p.Nonneg ∧ (∀ i,|f.diag i|=1) ∧ (∀ i,0<f.diagonalLower d i) ∧
    (∑ i,p.weight i)=p.constant+p.horizontal+p.vertical ∧
    (∑ i,p.weight i*f.diag i*f.horizontal i)=p.horizontal ∧
    (∑ i,p.weight i*f.diag i*f.vertical i)=p.vertical ∧ 0<M.1 ∧ M.2.1^2≤M.1*M.2.2

instance (f : CornerChart) (p : CornerProfile) (d : ℚ) : Decidable (f.DiagonalValid p d) := by
  unfold CornerChart.DiagonalValid
  infer_instance

private theorem quadratic_nonnegative {A B C : ℝ} (ha : 0<A) (hD : B^2≤A*C) (u v : ℝ) :
    0≤A*u^2+2*B*u*v+C*v^2 := by
  have h := add_nonneg (sq_nonneg (A*u+B*v)) (mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg v))
  rw [show (A*u+B*v)^2+(A*C-B^2)*v^2=A*(A*u^2+2*B*u*v+C*v^2) by ring] at h
  exact (mul_nonneg_iff_of_pos_left ha).mp h

private theorem matrix_difference {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (H : f.DiagonalValid p d) (s t : ℝ) :
    (∑ i,(p.weight i:ℝ)/(f.diagonalLower d i:ℝ)*((f.horizontal i:ℝ)*s+(f.vertical i:ℝ)*t)^2)
      ≤ (p.horizontal:ℝ)*s^2+(p.vertical:ℝ)*t^2 := by
  have hA : (0:ℝ)<(f.diagonalMatrix p d).1 := by exact_mod_cast H.2.2.2.2.2.2.1
  have hD : (((f.diagonalMatrix p d).2.1:ℚ):ℝ)^2≤
      ((f.diagonalMatrix p d).1:ℝ)*((f.diagonalMatrix p d).2.2:ℝ) := by
    exact_mod_cast H.2.2.2.2.2.2.2
  have P := quadratic_nonnegative hA hD s t
  simp only [CornerChart.diagonalMatrix,CornerChart.diagonalGram,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_div] at P
  rw [←sub_nonneg]
  convert P using 1
  simp only [Fin.sum_univ_four]
  ring

private theorem directional_loss {d u a : ℝ} (hl : -d≤u) (hh : u≤0) :
    -(d*max 0 a)≤a*u := by
  calc
    _ = (-d)*max 0 a := by ring
    _ ≤ u*max 0 a := mul_le_mul_of_nonneg_right hl (le_max_left _ _)
    _ ≤ u*a := mul_le_mul_of_nonpos_left (le_max_right _ _) hh
    _ = _ := mul_comm _ _

private theorem row_lower {f : CornerChart} {d : ℚ} {i : Fin 4}
    (habs : |(f.diag i:ℝ)|=1) (hd : 0≤d) {u v t : ℝ}
    (hu : -(d:ℝ)≤u ∧ u≤0) (hv : -(d:ℝ)≤v ∧ v≤0) (ht : t∈Icc (0:ℝ) 1) :
    (f.diagonalLower d i:ℝ)≤|(f.diag i:ℝ)+t*((f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v)| := by
  let x : ℝ := f.diag i
  let a : ℝ := f.horizontal i
  let b : ℝ := f.vertical i
  let m : ℝ := (d:ℝ)*(max 0 (x*a)+max 0 (x*b))
  have hm : 0≤m := mul_nonneg (by exact_mod_cast hd) (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have h₀ := directional_loss hu.1 hu.2 (a:=x*a)
  have h₁ := directional_loss hv.1 hv.2 (a:=x*b)
  have h₂ : -m≤x*(a*u+b*v) := by dsimp [m]; linarith only [h₀,h₁]
  have h₃ := (mul_le_mul_of_nonpos_right ht.2 (neg_nonpos.mpr hm)).trans
    (mul_le_mul_of_nonneg_left h₂ ht.1)
  change |x|=1 at habs
  have hx : x^2=1 := by rw [←sq_abs,habs]; norm_num
  have h₄ : 1-m≤x*(x+t*(a*u+b*v)) := by nlinarith only [hx,h₃]
  have h₅ : (f.diagonalLower d i:ℝ)=1-m := by
    unfold CornerChart.diagonalLower m
    push_cast
    rfl
  rw [h₅]
  calc
    _ ≤ x*(x+t*(a*u+b*v)) := h₄
    _ ≤ |x*(x+t*(a*u+b*v))| := le_abs_self _
    _ = _ := by rw [abs_mul,habs,one_mul]

private theorem inner_curvature_bound {q : ℝ} (hq : 1<q) (hq₂ : q≤2)
    {m a : ℝ} (hm : 0<m) (hm₁ : m≤1) (h : m≤|a|) : |a|^(q-2)≤1/m := by
  calc
    _ ≤ m^(q-2) := Real.rpow_le_rpow_of_nonpos hm h (sub_nonpos.mpr hq₂)
    _ ≤ m^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by linarith only [hq])
    _ = _ := by rw [Real.rpow_neg_one,one_div]

private theorem outer_point_bounds {d u t : ℝ} (hd : d<1)
    (hu : -d≤u ∧ u≤0) (ht : t∈Icc (0:ℝ) 1) : 0<1+t*u ∧ 1+t*u≤1 := by
  have h₁ := mul_le_mul_of_nonpos_right ht.2 hu.2
  have h₂ := mul_nonpos_of_nonneg_of_nonpos ht.1 hu.2
  constructor <;> linarith only [hd,hu.1,h₁,h₂]

theorem cornerDiagonal_sound {q x y : ℝ} {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1) (H : f.DiagonalValid p d)
    (hx : 1-(d:ℝ)≤x ∧ x≤1) (hy : 1-(d:ℝ)≤y ∧ y≤1) : f.residual p q x y≤0 := by
  let u := x-1
  let v := y-1
  let a : Fin 2 → ℝ := ![(p.horizontal:ℝ),(p.vertical:ℝ)]
  let ones : Fin 2 → ℝ := fun _ => 1
  let direction : Fin 2 → ℝ := ![u,v]
  let w : Fin 4 → ℝ := fun i => p.weight i
  let b : Fin 4 → ℝ := fun i => f.diag i
  let z : Fin 4 → ℝ := fun i => (f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v
  let m : Fin 4 → ℝ := fun i => f.diagonalLower d i
  have hu : -(d:ℝ)≤u ∧ u≤0 := by dsimp [u]; constructor <;> linarith only [hx.1,hx.2]
  have hv : -(d:ℝ)≤v ∧ v≤0 := by dsimp [v]; constructor <;> linarith only [hy.1,hy.2]
  have hd' : (d:ℝ)<1 := by exact_mod_cast hd₁
  have hb (i : Fin 4) : |b i|=1 := by dsimp [b]; exact_mod_cast H.2.1 i
  have hM (i : Fin 4) : 0<m i := by dsimp [m]; exact_mod_cast H.2.2.1 i
  have hM₁ (i : Fin 4) : m i≤1 := by
    have h := mul_nonneg hd (add_nonneg (le_max_left 0 (f.diag i*f.horizontal i))
      (le_max_left 0 (f.diag i*f.vertical i)))
    dsimp [m]
    exact_mod_cast (sub_le_self 1 h : f.diagonalLower d i≤1)
  have hA (i : Fin 2) : 0≤a i := by
    fin_cases i
    · change (0:ℝ)≤(p.horizontal:ℝ)
      exact_mod_cast H.1.2.1
    · change (0:ℝ)≤(p.vertical:ℝ)
      exact_mod_cast H.1.2.2
  have hw (i : Fin 4) : 0≤w i := by dsimp [w]; exact_mod_cast H.1.1 i
  have hSides (i : Fin 2) : -(d:ℝ)≤direction i ∧ direction i≤0 := by
    fin_cases i
    · exact hu
    · exact hv
  have hOuter (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 2) :
      0<ones i+t*direction i ∧ ones i+t*direction i≤1 :=
    outer_point_bounds hd' (hSides i) ht
  have hInner (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 4) : m i≤|b i+t*z i| :=
    row_lower (hb i) hd hu hv ht
  have hCurv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      0≤momentRayCurvature q a ones direction t-momentRayCurvature q w b z t := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ i,w i/m i*(z i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [div_eq_mul_inv]
        have h := inner_curvature_bound hq hq₂ (hM i) (hM₁ i) (hInner t ht i)
        rw [one_div] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hw i)) (sq_nonneg _)
      _ ≤ (p.horizontal:ℝ)*u^2+(p.vertical:ℝ)*v^2 := matrix_difference H u v
      _ = ∑ i,a i*(direction i)^2 := by rw [Fin.sum_univ_two]; rfl
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl,hh⟩ := hOuter t ht i
        have h : (1:ℝ)≤|ones i+t*direction i|^(q-2) := by
          rw [abs_of_pos hl,←Real.rpow_zero (ones i+t*direction i)]
          exact Real.rpow_le_rpow_of_exponent_ge hl hh (sub_nonpos.mpr hq₂)
        have hwq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hA i)) (sq_nonneg (direction i))
        simpa only [mul_one] using hwq
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (∀ i,ones i+t*direction i≠0) ∧ (∀ i,b i+t*z i≠0) :=
    ⟨fun i => (hOuter t ht i).1.ne',fun i => abs_pos.mp ((hM i).trans_le (hInner t ht i))⟩
  have hT := momentRay_deficit_taylor hq a ones direction w b z hz hCurv
  have hMoment (i : Fin 4) : moment q (b i)=1 := by unfold moment; rw [hb,Real.one_rpow]
  have hSigned (i : Fin 4) : signedMoment q (b i)=b i := by
    rcases le_total 0 (b i) with h | h
    · have hB : b i=1 := by simpa only [abs_of_nonneg h] using hb i
      rw [hB]
      norm_num [signedMoment]
    · have hB : b i= -1 := by have J := hb i; rw [abs_of_nonpos h] at J; linarith only [J]
      rw [hB]
      norm_num [signedMoment]
  have hMass : (∑ i,w i)=(p.constant:ℝ)+(p.horizontal:ℝ)+(p.vertical:ℝ) := by
    dsimp [w]
    exact_mod_cast H.2.2.2.1
  have gX : (∑ i,w i*b i*(f.horizontal i:ℝ))=(p.horizontal:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.1
  have gY : (∑ i,w i*b i*(f.vertical i:ℝ))=(p.vertical:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.2.1
  have hStart : momentRayValue q a ones direction 0-momentRayValue q w b z 0= -(p.constant:ℝ) := by
    simp only [momentRayValue,zero_mul,add_zero,hMoment,mul_one,hMass]
    rw [Fin.sum_univ_two]
    simp [a,ones,moment]
  have hSlope : momentRaySlope q a ones direction 0=momentRaySlope q w b z 0 := by
    simp only [momentRaySlope,zero_mul,add_zero,hSigned]
    have hOut : (∑ i,a i*(q*signedMoment q (ones i)*direction i))=q*((p.horizontal:ℝ)*u+(p.vertical:ℝ)*v) := by
      rw [Fin.sum_univ_two]
      simp [a,ones,direction,signedMoment]
      ring
    rw [hOut,←gX,←gY]
    simp only [Fin.sum_univ_four,z]
    ring
  have hIn (i : Fin 4) : b i+z i=(f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y := by
    dsimp [b,z,u,v,CornerChart.diag]
    push_cast
    ring
  have hEnd : momentRayValue q a ones direction 1=(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y := by
    simp only [momentRayValue,Fin.sum_univ_two,one_mul]
    dsimp [a,ones,direction,u,v]
    rw [show (1:ℝ)+(x-1)=x by ring,show (1:ℝ)+(y-1)=y by ring]
  rw [hStart,hSlope,sub_self,hEnd] at hT
  simp only [momentRayValue,one_mul,hIn,w,mul_zero,zero_div,add_zero] at hT
  unfold CornerChart.residual
  linarith only [hT]

def RayRectangle.Diagonal (D : RayRectangle) (d : ℚ) : Prop :=
  1-d≤D.horizontal.lo ∧ D.horizontal.hi≤1 ∧ 1-d≤D.vertical.lo ∧ D.vertical.hi≤1

instance (D : RayRectangle) (d : ℚ) : Decidable (D.Diagonal d) := by
  unfold RayRectangle.Diagonal
  infer_instance

theorem cornerCheck_diagonal {f : CornerChart} {ps : List CornerProfile} {q : ℝ} {d : ℚ}
    (rect : RayRectangle) (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1)
    (hr : rect.Diagonal d) (H : ps.Forall (fun p => f.DiagonalValid p d)) : CornerCheck f ps q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hp
  have h₀ : 1-(d:ℝ)≤rect.horizontal.lo := by exact_mod_cast hr.1
  have h₁ : (rect.horizontal.hi:ℝ)≤1 := by exact_mod_cast hr.2.1
  have h₂ : 1-(d:ℝ)≤rect.vertical.lo := by exact_mod_cast hr.2.2.1
  have h₃ : (rect.vertical.hi:ℝ)≤1 := by exact_mod_cast hr.2.2.2
  exact cornerDiagonal_sound hq hq₂ hd hd₁ (List.forall_iff_forall_mem.mp H p hp)
    ⟨h₀.trans hx.1,hx.2.trans h₁⟩ ⟨h₂.trans hy.1,hy.2.trans h₃⟩


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfDirectBox10Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(721/1000:ℚ), (223/1000:ℚ), (7/125:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(23721/100000:ℚ), (38223/100000:ℚ), (4757/12500:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)] ![(23721/100000:ℚ), (33223/100000:ℚ), (2691/6250:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)] ![(18721/100000:ℚ), (40723/100000:ℚ), (10139/25000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)] ![(18721/100000:ℚ), (38223/100000:ℚ), (2691/6250:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)] ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)] ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)] ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def diagRadius : ℚ := (1/32:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (7/125:ℚ) (103734917251,103734917257) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (243/125:ℚ) (28679577367947,28679577368153) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (553/4000:ℚ) (434496688961,434496688973) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1447/4000:ℚ) (1995694658493,1995694658518) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (6553/4000:ℚ) (21866765161056,21866765161174) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (167/2000:ℚ) (195395023997,195395024005) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1833/2000:ℚ) (8709262566526,8709262566537) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2167/2000:ℚ) (11355402305511,11355402305524) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1111/4000:ℚ) (1312842295239,1312842295260) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (889/4000:ℚ) (922080202990,922080203008) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2889/4000:ℚ) (5970697473629,5970697473652) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (3111/4000:ℚ) (6714064742783,6714064742804) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw17 := cornerPower qLo qHi (133/400:ℚ) (1746054105318,1746054105342) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (267/400:ℚ) (5269408236695,5269408236720) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (533/400:ℚ) (15761330109855,15761330109906) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (26/125:ℚ) (830148825980,830148825997) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (73/250:ℚ) (1421189097880,1421189097902) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (151/125:ℚ) (13491896886808,13491896886838) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (1609/4000:ℚ) (2361245127518,2361245127544) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2391/4000:ℚ) (4423763716543,4423763716570) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (391/4000:ℚ) (250826226242,250826226251) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3609/4000:ℚ) (8495614490882,8495614490894) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw23,pw24,pw25,pw26]⟩

private def gap2Cap : ℚ := pw15.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw27 := cornerPower qLo qHi (2441/8000:ℚ) (1523760224263,1523760224286) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3559/8000:ℚ) (2769940386271,2769940386298) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1559/8000:ℚ) (748669424203,748669424219) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (8441/8000:ℚ) (10887692049538,10887692049547) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (2999/8000:ℚ) (2111669989054,2111669989079) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (3001/8000:ℚ) (2113902446881,2113902446906) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (5001/8000:ℚ) (4749141791463,4749141791490) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (4999/8000:ℚ) (4746131860989,4746131861016) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw36.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def pw37 := cornerPower qLo qHi (59/125:ℚ) (3042357844485,3042357844512) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (66/125:ℚ) (3634002052334,3634002052362) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw37,pw38,pw38,pw37]⟩

private def gap4Cap : ℚ := pw35.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_leaf box_00111 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt6 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw39 := cornerPower qLo qHi (223/1000:ℚ) (927016888040,927016888058) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1777/1000:ℚ) (24873975943472,24873975943627) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw39,pw39,pw40,pw39]⟩

private def pw41 := cornerPower qLo qHi (1669/4000:ℚ) (2502317667516,2502317667542) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (331/4000:ℚ) (192620660085,192620660093) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (6331/4000:ℚ) (20704323884701,20704323884806) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw41,pw42,pw43,pw42]⟩

private def gap5Cap : ℚ := pw3.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_leaf box_010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw44 := cornerPower qLo qHi (139/400:ℚ) (1872537768360,1872537768384) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (61/400:ℚ) (507590317356,507590317369) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (461/400:ℚ) (12522717083459,12522717083481) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw44,pw45,pw46,pw44]⟩

private def pw47 := cornerPower qLo qHi (3557/8000:ℚ) (2767473665284,2767473665311) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (2443/8000:ℚ) (1525739479901,1525739479924) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (8443/8000:ℚ) (10891781086254,10891781086263) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1557/8000:ℚ) (747147721000,747147721016) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw47,pw48,pw49,pw50]⟩

private def gap6Cap : ℚ := pw15.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw51 := cornerPower qLo qHi (2167/4000:ℚ) (3785134101838,3785134101866) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1833/4000:ℚ) (2903087522173,2903087522201) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3833/4000:ℚ) (9346405877535,9346405877543) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (167/4000:ℚ) (65131674665,65131674670) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw51,pw52,pw53,pw54]⟩

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_leaf box_01101 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt9 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw55 := cornerPower qLo qHi (1223/2000:ℚ) (4586130422674,4586130422701) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (777/2000:ℚ) (2234601928388,2234601928414) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (2777/2000:ℚ) (16824024065621,16824024065683) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw55,pw56,pw57,pw56]⟩

private def gap7Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw58 := cornerPower qLo qHi (2107/4000:ℚ) (3620375708914,3620375708942) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (3893/4000:ℚ) (9579352070741,9579352070747) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4107/4000:ℚ) (10427282453758,10427282453764) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw58,pw59,pw58,pw60]⟩

private def pw61 := cornerPower qLo qHi (1193/2000:ℚ) (4409110412651,4409110412679) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1807/2000:ℚ) (8514277119868,8514277119880) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (193/2000:ℚ) (245761512491,245761512500) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw61,pw62,pw63,pw61]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt16 pt6 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw64 := cornerPower qLo qHi (799/1600:ℚ) (3326731737765,3326731737793) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (1201/1600:ℚ) (6346732084560,6346732084582) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1/1600:ℚ) (83481448,83481451) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1199/1600:ℚ) (6329988651255,6329988651278) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (3497/8000:ℚ) (2693850095214,2693850095241) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (4503/8000:ℚ) (4021724491662,4021724491689) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (2503/8000:ℚ) (1585556566117,1585556566140) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (5497/8000:ℚ) (5517060859505,5517060859530) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (2137/4000:ℚ) (3702416653692,3702416653720) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2863/4000:ℚ) (5885755223258,5885755223282) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (863/4000:ℚ) (879704880347,879704880365) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw72,pw73,pw74,pw72]⟩

private def gap8Cap : ℚ := pw35.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def pw75 := cornerPower qLo qHi (4553/8000:ℚ) (4092732176769,4092732176797) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (5447/8000:ℚ) (5437735390804,5437735390830) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (3447/8000:ℚ) (2633058549879,2633058549905) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (2553/8000:ℚ) (1636049777746,1636049777769) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw75,pw76,pw77,pw78]⟩

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_leaf box_100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt20 pt9 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw79 := cornerPower qLo qHi (5051/8000:ℚ) (4824618622018,4824618622045) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (6949/8000:ℚ) (7999291597431,7999291597446) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (949/8000:ℚ) (340881973135,340881973146) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (3051/8000:ℚ) (2169996176956,2169996176982) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw79,pw80,pw81,pw82]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw36.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt17 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw83 := cornerPower qLo qHi (533/800:ℚ) (5253776703298,5253776703324) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (667/800:ℚ) (7496262369555,7496262369573) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (267/800:ℚ) (1756469412230,1756469412253) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (133/800:ℚ) (582018035105,582018035119) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw83,pw84,pw85,pw86]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_leaf box_100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt22 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw87 := cornerPower qLo qHi (721/1000:ℚ) (5954327553014,5954327553038) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1279/1000:ℚ) (14770180593847,14770180593888) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw87,pw88,pw87,pw87]⟩

private def pw89 := cornerPower qLo qHi (3163/4000:ℚ) (6892804429765,6892804429786) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (4837/4000:ℚ) (13514031222096,13514031222127) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1163/4000:ℚ) (1411558492362,1411558492384) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw89,pw90,pw91,pw91]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt24 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw92 := cornerPower qLo qHi (1321/1600:ℚ) (7380808101971,7380808101989) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1879/1600:ℚ) (12901528207309,12901528207334) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (121/1600:ℚ) (167003929010,167003929018) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw92,pw93,pw94,pw94]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt25 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw95 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1457/2000:ℚ) (6052795557856,6052795557880) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2043/2000:ℚ) (10342903472541,10342903472547) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (43/2000:ℚ) (22749795196,22749795200) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (457/2000:ℚ) (963515432949,963515432967) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw95,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (6107/8000:ℚ) (6518445233804,6518445233826) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (7893/8000:ℚ) (9788842093842,9788842093846) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1893/8000:ℚ) (1018379306892,1018379306910) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (107/8000:ℚ) (10721262287,10721262291) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw7,pw95,![pw100,pw101,pw102,pw103]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt27 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw104 := cornerPower qLo qHi (1721/2000:ℚ) (7881022785560,7881022785575) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (2279/2000:ℚ) (12299574446793,12299574446813) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (279/2000:ℚ) (440739725570,440739725582) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw104,pw105,pw106,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap11Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw107.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw107 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt26 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def pw108 := cornerPower qLo qHi (811/1600:ℚ) (3406269041715,3406269041743) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (789/1600:ℚ) (3260981923994,3260981924021) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1189/1600:ℚ) (6246516653294,6246516653317) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (411/1600:ℚ) (1159928582208,1159928582228) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (151/250:ℚ) (4497298962276,4497298962303) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (323/500:ℚ) (5002944178452,5002944178478) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (13/125:ℚ) (276716275325,276716275335) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw112,pw113,pw113,pw114]⟩

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_leaf box_110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt21 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_110001 : RayRectangle := box_11000.half false true

private def pw115 := cornerPower qLo qHi (5111/8000:ℚ) (4915769251362,4915769251388) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (4889/8000:ℚ) (4581673631461,4581673631488) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (6889/8000:ℚ) (7890097290843,7890097290859) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (889/8000:ℚ) (307360067662,307360067673) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw115,pw116,pw117,pw118]⟩

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_leaf box_110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt14 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def pw119 := cornerPower qLo qHi (5609/8000:ℚ) (5696283236314,5696283236339) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6391/8000:ℚ) (7005394602371,7005394602391) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4391/8000:ℚ) (3864338732979,3864338733007) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (391/8000:ℚ) (83608742080,83608742085) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw119,pw120,pw121,pw122]⟩

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_leaf box_110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt23 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110011 : RayRectangle := box_11001.half false true

private def pw123 := cornerPower qLo qHi (92/125:ℚ) (6151858359590,6151858359613) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (191/250:ℚ) (6526905987855,6526905987877) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (33/125:ℚ) (1211334017443,1211334017464) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw123,pw124,pw124,pw125]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt33 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw126 := cornerPower qLo qHi (5669/8000:ℚ) (5793162546131,5793162546156) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (4331/8000:ℚ) (3780982223041,3780982223068) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (10331/8000:ℚ) (14997326599382,14997326599426) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw126,pw127,pw128,pw127]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt32 pt15 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw129 := cornerPower qLo qHi (3223/4000:ℚ) (7101188080072,7101188080091) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2777/4000:ℚ) (5608008021890,5608008021915) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4777/4000:ℚ) (13249304464942,13249304464971) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw129,pw130,pw131,pw130]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def pw132 := cornerPower qLo qHi (3193/4000:ℚ) (6996709931125,6996709931144) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (3807/4000:ℚ) (9246121134302,9246121134310) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1807/4000:ℚ) (2838092373287,2838092373314) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (807/4000:ℚ) (790961846973,790961846990) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw95,![pw132,pw133,pw134,pw135]⟩

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_leaf box_111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt28 pt33 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half true true

private def pw136 := cornerPower qLo qHi (7163/8000:ℚ) (8393240507988,8393240508001) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (8837/8000:ℚ) (11708302790008,11708302790024) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2837/8000:ℚ) (1933754338958,1933754338982) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw136,pw137,pw138,pw138]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt29 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw139 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2399/3200:ℚ) (6334172979137,6334172979159) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2801/3200:ℚ) (8097122891443,8097122891457) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1601/3200:ℚ) (3336635942097,3336635942125) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (401/3200:ℚ) (371839000952,371839000963) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw139,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (12553/16000:ℚ) (6807515080107,6807515080128) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (13447/16000:ℚ) (7591785434821,7591785434838) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (11447/16000:ℚ) (5881682786137,5881682786161) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (5447/16000:ℚ) (1812578463600,1812578463624) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw139,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt39 pt34 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw149 := cornerPower qLo qHi (1333/1600:ℚ) (7487357804719,7487357804736) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1467/1600:ℚ) (8714911300746,8714911300758) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (1067/1600:ℚ) (5261590327573,5261590327599) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (667/1600:ℚ) (2498754123183,2498754123210) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw95,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap13Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw153.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw153 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw154 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (13549/16000:ℚ) (7683259740594,7683259740610) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16451/16000:ℚ) (10450430323976,10450430323982) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (6451/16000:ℚ) (2369973457136,2369973457161) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4451/16000:ℚ) (1316121401819,1316121401840) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw154,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (14107/16000:ℚ) (8190790620695,8190790620709) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (15893/16000:ℚ) (9894213146658,9894213146662) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (9893/16000:ℚ) (4667373449976,4667373450003) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (7893/16000:ℚ) (3262947364612,3262947364639) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw154,![pw159,pw160,pw161,pw162]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw107.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw107 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw163 := cornerPower qLo qHi (3721/4000:ℚ) (8917264901060,8917264901070) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (4279/4000:ℚ) (11127851970131,11127851970142) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (2279/4000:ℚ) (4099858148934,4099858148962) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw163,pw164,pw165,pw165]⟩

private def pw166 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap15Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw166.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw166 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt38 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw167 := cornerPower qLo qHi (6167/8000:ℚ) (6620241264064,6620241264086) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (5833/8000:ℚ) (6061028108440,6061028108464) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (7833/8000:ℚ) (9671165042055,9671165042060) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (3833/8000:ℚ) (3115468625843,3115468625870) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw95,pw3,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (13111/16000:ℚ) (7293329608610,7293329608628) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (12889/16000:ℚ) (7098569165065,7098569165084) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (14889/16000:ℚ) (8922013261408,8922013261418) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (8889/16000:ℚ) (3939229251028,3939229251056) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw95,pw139,![pw171,pw172,pw173,pw174]⟩

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_leaf box_1111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt40 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw175 := cornerPower qLo qHi (217/250:ℚ) (7990170926282,7990170926298) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (441/500:ℚ) (8195392393471,8195392393485) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (79/125:ℚ) (4832190442715,4832190442742) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw175,pw176,pw176,pw177]⟩

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_leaf box_1111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt41 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw178 := cornerPower qLo qHi (13669/16000:ℚ) (7791393348772,7791393348788) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (12331/16000:ℚ) (6617689272579,6617689272600) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (18331/16000:ℚ) (12405597091294,12405597091315) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw139,![pw178,pw179,pw180,pw179]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt46 pt36 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw181 := cornerPower qLo qHi (7223/8000:ℚ) (8504943916108,8504943916120) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (6777/8000:ℚ) (7687754165606,7687754165622) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (8777/8000:ℚ) (11582556488203,11582556488217) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw95,![pw181,pw182,pw183,pw182]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw184 := cornerPower qLo qHi (13609/16000:ℚ) (7737256825142,7737256825158) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (14391/16000:ℚ) (8453678865861,8453678865873) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (12391/16000:ℚ) (6668798054211,6668798054232) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (8391/16000:ℚ) (3595216818365,3595216818393) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw139,pw95,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (7193/8000:ℚ) (8449024080803,8449024080815) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (7807/8000:ℚ) (9620334939879,9620334939884) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (5807/8000:ℚ) (6018263967755,6018263967779) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (4807/8000:ℚ) (4460475411251,4460475411278) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw139,pw154,![pw188,pw189,pw190,pw191]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt43 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw192 := cornerPower qLo qHi (2933/3200:ℚ) (8710203928358,8710203928369) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3067/3200:ℚ) (9349304628629,9349304628637) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2667/3200:ℚ) (7491809598870,7491809598887) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2267/3200:ℚ) (5790733219588,5790733219612) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw95,pw154,![pw192,pw193,pw194,pw195]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt47 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw196 := cornerPower qLo qHi (15163/16000:ℚ) (9183646142552,9183646142561) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (16837/16000:ℚ) (10841729448945,10841729448954) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (10837/16000:ℚ) (5392709849753,5392709849779) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw139,pw0,![pw196,pw197,pw198,pw198]⟩

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_leaf box_11111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt44 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw199 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (29549/32000:ℚ) (8813509990479,8813509990489) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (32451/32000:ℚ) (10224299676186,10224299676191) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (22451/32000:ℚ) (5702320516092,5702320516116) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (20451/32000:ℚ) (4918437253272,4918437253299) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw139,pw199,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (30107/32000:ℚ) (9078753765728,9078753765737) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (31893/32000:ℚ) (9947054670793,9947054670796) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (25893/32000:ℚ) (7148827070360,7148827070379) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (23893/32000:ℚ) (6293628081664,6293628081687) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw95,pw199,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap16Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw166.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw166 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_leaf box_111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def pw209 := cornerPower qLo qHi (7721/8000:ℚ) (9452910137442,9452910137448) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8279/8000:ℚ) (10558367063258,10558367063265) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (6279/8000:ℚ) (6811813221203,6811813221224) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw95,pw0,![pw209,pw210,pw211,pw211]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw212.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw212 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_leaf box_111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt53 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw213 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (28553/32000:ℚ) (8347321808184,8347321808197) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (29447/32000:ℚ) (8765338911382,8765338911393) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (27447/32000:ℚ) (7840687996036,7840687996052) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (21447/32000:ℚ) (5303465959934,5303465959960) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw95,pw213,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (14167/16000:ℚ) (8246074817234,8246074817248) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (13833/16000:ℚ) (7940075920401,7940075920416) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (15833/16000:ℚ) (9835075292589,9835075292593) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (11833/16000:ℚ) (6199120824599,6199120824621) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw154,pw95,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (29111/32000:ℚ) (8607348102664,8607348102676) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (28889/32000:ℚ) (8503544261416,8503544261428) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (30889/32000:ℚ) (9455335862335,9455335862341) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (24889/32000:ℚ) (6714492324987,6714492325008) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw154,pw213,![pw222,pw223,pw224,pw225]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw107.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw107 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw226 := cornerPower qLo qHi (467/500:ℚ) (8974306765759,8974306765768) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (941/1000:ℚ) (9081143605833,9081143605841) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (102/125:ℚ) (7244896960825,7244896960844) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw154,pw154,![pw226,pw227,pw227,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw229.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw229 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_leaf box_111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt52 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw230 := cornerPower qLo qHi (29669/32000:ℚ) (8870306494218,8870306494228) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (28331/32000:ℚ) (8244691040011,8244691040024) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (34331/32000:ℚ) (11178902505961,11178902505972) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw213,![pw230,pw231,pw232,pw231]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt49 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw233 := cornerPower qLo qHi (15223/16000:ℚ) (9241309817039,9241309817047) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (14777/16000:ℚ) (8815873822446,8815873822457) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (16777/16000:ℚ) (10780557688505,10780557688514) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw154,![pw233,pw234,pw235,pw234]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw236 := cornerPower qLo qHi (29609/32000:ℚ) (8841891411062,8841891411072) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (30391/32000:ℚ) (9214864097607,9214864097615) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (28391/32000:ℚ) (8272382864696,8272382864709) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (24391/32000:ℚ) (6502803519606,6502803519628) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw213,pw154,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (15193/16000:ℚ) (9212461328493,9212461328501) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (15807/16000:ℚ) (9809489543907,9809489543911) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (13807/16000:ℚ) (7916435143638,7916435143654) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (12807/16000:ℚ) (7027123670088,7027123670108) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw213,pw199,![pw240,pw241,pw242,pw243]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt55 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw244 := cornerPower qLo qHi (6133/6400:ℚ) (9346888979679,9346888979686) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (6267/6400:ℚ) (9672632761626,9672632761631) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (5867/6400:ℚ) (8712557497216,8712557497227) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (5467/6400:ℚ) (7790038238312,7790038238328) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw154,pw199,![pw244,pw245,pw246,pw247]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt60 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def pw248 := cornerPower qLo qHi (31163/32000:ℚ) (9588616353809,9588616353815) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (32837/32000:ℚ) (10417726906308,10417726906314) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (26837/32000:ℚ) (7566298770865,7566298770882) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw213,pw0,![pw248,pw249,pw250,pw250]⟩

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_leaf box_1111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def box_11111110110 : RayRectangle := box_1111111011.half true false

private def pw251 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (61549/64000:ℚ) (9399844390949,9399844390955) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (64451/64000:ℚ) (10111920304917,10111920304921) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (54451/64000:ℚ) (7740636275386,7740636275403) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (52451/64000:ℚ) (7294872601830,7294872601849) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw213,pw251,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (62107/64000:ℚ) (9535270211953,9535270211959) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (63893/64000:ℚ) (9973514368790,9973514368793) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (57893/64000:ℚ) (8530385773921,8530385773933) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (55893/64000:ℚ) (8068047726606,8068047726621) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw154,pw251,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (31/32:ℚ) pw212.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw212 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110110 : CornerCheck form profiles criticalQ box_11111110110 :=
  cornerCheck_leaf box_11111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11111110111 : RayRectangle := box_1111111011.half true true

private def pw261 := cornerPower qLo qHi (15721/16000:ℚ) (9725035151690,9725035151695) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (16279/16000:ℚ) (10277784022571,10277784022576) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (14279/16000:ℚ) (8349638704770,8349638704784) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw154,pw0,![pw261,pw262,pw263,pw263]⟩

private def pw264 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (1:ℚ) pw264.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw264 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110111 : CornerCheck form profiles criticalQ box_11111110111 :=
  cornerCheck_leaf box_11111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt66 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_split box_1111111011 true check_11111110110 check_11111110111

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def pw265 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (60553/64000:ℚ) (9159898704141,9159898704150) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (61447/64000:ℚ) (9375166489684,9375166489691) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (59447/64000:ℚ) (8896146013061,8896146013071) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (53447/64000:ℚ) (7515643281500,7515643281517) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw154,pw265,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (30167/32000:ℚ) (9107447164648,9107447164657) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (29833/32000:ℚ) (8948145914799,8948145914809) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (31833/32000:ℚ) (9917411116230,9917411116233) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (27833/32000:ℚ) (8016174960530,8016174960545) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw199,pw154,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (61111/64000:ℚ) (9294044066983,9294044066991) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (60889/64000:ℚ) (9240588199169,9240588199177) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (62889/64000:ℚ) (9726260755539,9726260755544) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (56889/64000:ℚ) (8297103631854,8297103631867) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw199,pw265,![pw274,pw275,pw276,pw277]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (29/32:ℚ) pw166.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw166 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_leaf box_11111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def pw278 := cornerPower qLo qHi (967/1000:ℚ) (9482033992803,9482033992809) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1941/2000:ℚ) (9536486934832,9536486934838) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (227/250:ℚ) (8581587631162,8581587631174) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw199,pw199,![pw278,pw279,pw279,pw280]⟩

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (15/16:ℚ) pw281.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw281 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_leaf box_11111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt65 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def box_11111111010 : RayRectangle := box_1111111101.half true false

private def pw282 := cornerPower qLo qHi (61669/64000:ℚ) (9428907857633,9428907857640) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (60331/64000:ℚ) (9106729422464,9106729422473) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (66331/64000:ℚ) (10583391992555,10583391992562) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw265,![pw282,pw283,pw284,pw283]⟩

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_leaf box_11111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt72 pt62 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111111011 : RayRectangle := box_1111111101.half true true

private def pw285 := cornerPower qLo qHi (31223/32000:ℚ) (9617893676261,9617893676267) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (30777/32000:ℚ) (9401054707514,9401054707521) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (32777/32000:ℚ) (10387572726557,10387572726563) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw0,pw199,![pw285,pw286,pw287,pw286]⟩

private theorem check_11111111011 : CornerCheck form profiles criticalQ box_11111111011 :=
  cornerCheck_leaf box_11111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_split box_1111111101 true check_11111111010 check_11111111011

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw288 := cornerPower qLo qHi (61609/64000:ℚ) (9414371985032,9414371985039) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (62391/64000:ℚ) (9604470814328,9604470814334) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (60391/64000:ℚ) (9121088232220,9121088232229) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (56391/64000:ℚ) (8182279856117,8182279856131) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw265,pw199,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (31193/32000:ℚ) (9603250897251,9603250897257) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (31807/32000:ℚ) (9904575718953,9904575718956) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (29807/32000:ℚ) (8935788781302,8935788781312) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (28807/32000:ℚ) (8465319967527,8465319967539) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw265,pw251,![pw292,pw293,pw294,pw295]⟩

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_leaf box_111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt68 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw296 := cornerPower qLo qHi (12533/12800:ℚ) (9671409656275,9671409656280) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (12667/12800:ℚ) (9835813707995,9835813707999) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (12267/12800:ℚ) (9348096775356,9348096775363) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (11867/12800:ℚ) (8869595707103,8869595707114) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw199,pw251,![pw296,pw297,pw298,pw299]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_leaf box_111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt77 pt73 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def box_111111111010 : RayRectangle := box_11111111101.half false false

private def pw300 := cornerPower qLo qHi (63163/64000:ℚ) (9793510945155,9793510945160) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (64837/64000:ℚ) (10208074830040,10208074830044) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (58837/64000:ℚ) (8751896767613,8751896767624) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw265,pw0,![pw300,pw301,pw302,pw302]⟩

private theorem check_111111111010 : CornerCheck form profiles criticalQ box_111111111010 :=
  cornerCheck_leaf box_111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_111111111011 : RayRectangle := box_11111111101.half false true

private def box_1111111110110 : RayRectangle := box_111111111011.half true false

private def pw303 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (125549/128000:ℚ) (9698208724479,9698208724484) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (128451/128000:ℚ) (10055902685732,10055902685736) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (118451/128000:ℚ) (8843666367845,8843666367855) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (116451/128000:ℚ) (8608168221750,8608168221762) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw265,pw303,![pw304,pw305,pw306,pw307]⟩

private def pw308 := cornerPower qLo qHi (126107/128000:ℚ) (9766614897999,9766614898003) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (127893/128000:ℚ) (9986753943869,9986753943872) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (121893/128000:ℚ) (9254422828643,9254422828650) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (119893/128000:ℚ) (9014911759820,9014911759830) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw199,pw303,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap24Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (63/64:ℚ) pw264.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw264 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110110 : CornerCheck form profiles criticalQ box_1111111110110 :=
  cornerCheck_leaf box_1111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt80 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111111110111 : RayRectangle := box_111111111011.half true true

private def pw313 := cornerPower qLo qHi (31721/32000:ℚ) (9862163899878,9862163899882) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (32279/32000:ℚ) (10138540885818,10138540885822) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (30279/32000:ℚ) (9161097525552,9161097525560) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw199,pw0,![pw313,pw314,pw315,pw315]⟩

private def pw316 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (1:ℚ) pw316.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw316 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110111 : CornerCheck form profiles criticalQ box_1111111110111 :=
  cornerCheck_leaf box_1111111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt79 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111111111011 : CornerCheck form profiles criticalQ box_111111111011 :=
  cornerCheck_split box_111111111011 true check_1111111110110 check_1111111110111

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_split box_11111111101 false check_111111111010 check_111111111011

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def pw317 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (124553/128000:ℚ) (9576549057639,9576549057645) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (125447/128000:ℚ) (9685723561649,9685723561654) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (123447/128000:ℚ) (9442118447439,9442118447446) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (117447/128000:ℚ) (8725153076391,8725153076402) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw199,pw317,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (62167/64000:ℚ) (9549874667624,9549874667629) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (61833/64000:ℚ) (9468681454677,9468681454683) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (63833/64000:ℚ) (9958673960004,9958673960007) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (59833/64000:ℚ) (8987873927390,8987873927400) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw251,pw199,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (125111/128000:ℚ) (9644637966909,9644637966914) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (124889/128000:ℚ) (9617527506441,9617527506447) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (126889/128000:ℚ) (9862779869587,9862779869591) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (120889/128000:ℚ) (9133898544296,9133898544305) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw251,pw317,![pw326,pw327,pw328,pw329]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (61/64:ℚ) pw212.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw212 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_leaf box_1111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def pw330 := cornerPower qLo qHi (1967/2000:ℚ) (9739746159539,9739746159544) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (3941/4000:ℚ) (9767228658451,9767228658456) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (477/500:ℚ) (9280789892982,9280789892990) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw251,pw251,![pw330,pw331,pw331,pw332]⟩

private def pw333 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (31/32:ℚ) pw333.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw333 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_leaf box_1111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt78 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def box_1111111111010 : RayRectangle := box_111111111101.half true false

private def pw334 := cornerPower qLo qHi (125669/128000:ℚ) (9712904749485,9712904749490) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (124331/128000:ℚ) (9549509455700,9549509455706) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (130331/128000:ℚ) (10290170063273,10290170063278) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw0,pw317,![pw334,pw335,pw336,pw335]⟩

private theorem check_1111111111010 : CornerCheck form profiles criticalQ box_1111111111010 :=
  cornerCheck_leaf box_1111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt85 pt75 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1111111111011 : RayRectangle := box_111111111101.half true true

private def pw337 := cornerPower qLo qHi (63223/64000:ℚ) (9808260079629,9808260079633) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (62777/64000:ℚ) (9698820894875,9698820894880) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (64777/64000:ℚ) (10193106491493,10193106491498) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw251,![pw337,pw338,pw339,pw338]⟩

private theorem check_1111111111011 : CornerCheck form profiles criticalQ box_1111111111011 :=
  cornerCheck_leaf box_1111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_split box_111111111101 true check_1111111111010 check_1111111111011

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def box_1111111111100 : RayRectangle := box_111111111110.half true false

private def box_11111111111000 : RayRectangle := box_1111111111100.half false false

private def pw340 := cornerPower qLo qHi (125609/128000:ℚ) (9705555710389,9705555710394) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (126391/128000:ℚ) (9801499042809,9801499042813) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (124391/128000:ℚ) (9556814673506,9556814673512) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (120391/128000:ℚ) (9074333173566,9074333173575) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw317,pw251,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (63193/64000:ℚ) (9800884488423,9800884488427) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (63807/64000:ℚ) (9952245649386,9952245649390) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (61807/64000:ℚ) (9462371763409,9462371763416) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (60807/64000:ℚ) (9220872032087,9220872032095) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw317,pw303,![pw344,pw345,pw346,pw347]⟩

private theorem check_11111111111000 : CornerCheck form profiles criticalQ box_11111111111000 :=
  cornerCheck_leaf box_11111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt81 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111111111001 : RayRectangle := box_1111111111100.half false true

private def pw348 := cornerPower qLo qHi (25333/25600:ℚ) (9835198360402,9835198360406) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (25467/25600:ℚ) (9917781459106,9917781459109) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (25067/25600:ℚ) (9672021201815,9672021201820) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (24667/25600:ℚ) (9428544359951,9428544359957) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw251,pw303,![pw348,pw349,pw350,pw351]⟩

private theorem check_11111111111001 : CornerCheck form profiles criticalQ box_11111111111001 :=
  cornerCheck_leaf box_11111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt90 pt86 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_split box_1111111111100 false check_11111111111000 check_11111111111001

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def box_11111111111010 : RayRectangle := box_1111111111101.half false false

private def pw352 := cornerPower qLo qHi (127163/128000:ℚ) (9896556711452,9896556711455) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (128837/128000:ℚ) (10103839729855,10103839729859) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (122837/128000:ℚ) (9368275474082,9368275474089) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw317,pw0,![pw352,pw353,pw354,pw354]⟩

private theorem check_11111111111010 : CornerCheck form profiles criticalQ box_11111111111010 :=
  cornerCheck_leaf box_11111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt82 pt90 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11111111111011 : RayRectangle := box_1111111111101.half false true

private def box_111111111110110 : RayRectangle := box_11111111111011.half true false

private def pw355 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (253549/256000:ℚ) (9848677724024,9848677724028) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (256451/256000:ℚ) (10027936965710,10027936965713) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (246451/256000:ℚ) (9415280234570,9415280234577) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (244451/256000:ℚ) (9294465905289,9294465905297) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw317,pw355,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (254107/256000:ℚ) (9883053189431,9883053189434) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (255893/256000:ℚ) (9993376161943,9993376161946) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (249893/256000:ℚ) (9624546657032,9624546657037) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (247893/256000:ℚ) (9502744147512,9502744147518) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw251,pw355,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (127/128:ℚ) pw316.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw316 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110110 : CornerCheck form profiles criticalQ box_111111111110110 :=
  cornerCheck_leaf box_111111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt93 pt91 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111111111110111 : RayRectangle := box_11111111111011.half true true

private def pw365 := cornerPower qLo qHi (63721/64000:ℚ) (9930993692081,9930993692085) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (64279/64000:ℚ) (10069182503848,10069182503852) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (62279/64000:ℚ) (9577158382559,9577158382565) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw251,pw0,![pw365,pw366,pw367,pw367]⟩

private def pw368 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (1:ℚ) pw368.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw368 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110111 : CornerCheck form profiles criticalQ box_111111111110111 :=
  cornerCheck_leaf box_111111111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt92 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11111111111011 : CornerCheck form profiles criticalQ box_11111111111011 :=
  cornerCheck_split box_11111111111011 true check_111111111110110 check_111111111110111

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_split box_1111111111101 false check_11111111111010 check_11111111111011

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 false check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 true check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 false check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(23721/100000:ℚ), (38223/100000:ℚ), (4757/12500:ℚ)], ![(23721/100000:ℚ), (33223/100000:ℚ), (2691/6250:ℚ)], ![(18721/100000:ℚ), (40723/100000:ℚ), (10139/25000:ℚ)], ![(18721/100000:ℚ), (38223/100000:ℚ), (2691/6250:ℚ)], ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)], ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfDirectBox10Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(23721/100000:ℚ), (38223/100000:ℚ), (4757/12500:ℚ)], ![(23721/100000:ℚ), (33223/100000:ℚ), (2691/6250:ℚ)], ![(18721/100000:ℚ), (40723/100000:ℚ), (10139/25000:ℚ)], ![(18721/100000:ℚ), (38223/100000:ℚ), (2691/6250:ℚ)], ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)], ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaHalfDirectBox10Chart2.center x y,?_⟩
  intro j
  have H := HlawkaHalfDirectBox10Chart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

