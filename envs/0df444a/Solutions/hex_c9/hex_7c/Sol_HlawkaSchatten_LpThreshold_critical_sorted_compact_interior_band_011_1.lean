-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_011_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:34.786689+00:00
-- url     : https://prove2.me/submissions/bec6d4cf-2a78-4208-bde9-8d2cf35249d8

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCompactBox011Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(466385/1048576:ℚ), (758675/2097152:ℚ), (524613/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)] ![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)] ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)] ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)] ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)],
  cornerProfileOf 1 ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)],
  cornerProfileOf 1 ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)] ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)] ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3321501/8388608:ℚ) (2302934576347,2302934576372) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (13455715/8388608:ℚ) (21147598612788,21147598612897) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (2973311/16777216:ℚ) (644070013658,644070013672) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (11361919/16777216:ℚ) (5391582303460,5391582303486) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (22192513/16777216:ℚ) (15579434324179,15579434324229) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (2157119/8388608:ℚ) (1161887503592,1161887503612) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (10425793/8388608:ℚ) (14114025171545,14114025171581) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (6351423/8388608:ℚ) (6434378921008,6434378921030) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (644547/16777216:ℚ) (57087440392,57087440397) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (9033155/16777216:ℚ) (3748302180840,3748302180868) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16132669/16777216:ℚ) (9397968107677,9397968107684) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (992737/8388608:ℚ) (339600628389,339600628399) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (7395871/8388608:ℚ) (8190334582033,8190334582047) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (9381345/8388608:ℚ) (11939602874970,11939602874987) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw16,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (1684217/16777216:ℚ) (261635882190,261635882200) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (6704391/16777216:ℚ) (2336756439755,2336756439781) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (10072825/16777216:ℚ) (4454736971676,4454736971703) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15092999/16777216:ℚ) (8456291083720,8456291083732) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw23 := cornerPower qLo qHi (2276931/33554432:ℚ) (140646775500,140646775507) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (27442755/33554432:ℚ) (7271058086778,7271058086796) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (39666109/33554432:ℚ) (13037032983151,13037032983177) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (2380597/33554432:ℚ) (150930368992,150930369000) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (22785227/33554432:ℚ) (5414686293962,5414686293987) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (27546421/33554432:ℚ) (7314639825989,7314639826007) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (14396619/33554432:ℚ) (2615430072323,2615430072350) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw31.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw32 := cornerPower qLo qHi (174095/4194304:ℚ) (64533044339,64533044344) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (4020209/4194304:ℚ) (9350155262010,9350155262018) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (4368399/4194304:ℚ) (10665819575170,10665819575177) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (378143/2097152:ℚ) (661956355768,661956355783) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1719009/2097152:ℚ) (7296854743463,7296854743481) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1426719/2097152:ℚ) (5430618600567,5430618600592) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (670433/2097152:ℚ) (1640621689480,1640621689503) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def gap3Cap : ℚ := pw30.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw39 := cornerPower qLo qHi (7038125/33554432:ℚ) (841261790412,841261790429) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (18127699/33554432:ℚ) (3768509369359,3768509369387) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (15426733/33554432:ℚ) (2918188275513,2918188275540) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (26516307/33554432:ℚ) (6885863696167,6885863696188) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw39,pw40,pw41,pw42]⟩

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw43 := cornerPower qLo qHi (8430885/67108864:ℚ) (373333214090,373333214101) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (50289371/67108864:ℚ) (6329922026374,6329922026397) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (50373925/67108864:ℚ) (6346798774686,6346798774708) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (25123547/67108864:ℚ) (2107163290985,2107163291010) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (4709361/33554432:ℚ) (445003209933,445003209946) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (20456463/33554432:ℚ) (4564160356955,4564160356982) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (21486577/33554432:ℚ) (4933768263504,4933768263530) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw47,pw48,pw49,pw48]⟩

private def pw50 := cornerPower qLo qHi (13088413/67108864:ℚ) (749628999887,749628999903) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (45631843/67108864:ℚ) (5426251957278,5426251957303) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (38254237/67108864:ℚ) (4103081181410,4103081181438) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (37243235/67108864:ℚ) (3932544025454,3932544025482) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw56 := cornerPower qLo qHi (2094763/8388608:ℚ) (1109105632768,1109105632788) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (6293845/8388608:ℚ) (6342173454377,6342173454400) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (4191915/8388608:ℚ) (3330324614389,3330324614416) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (4196693/8388608:ℚ) (3336343054897,3336343054925) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw56,pw57,pw58,pw59]⟩

private def gap5Cap : ℚ := pw54.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_leaf box_0011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt9 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw60 := cornerPower qLo qHi (17745941/67108864:ℚ) (1214499971803,1214499971824) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (40974315/67108864:ℚ) (4575019621636,4575019621663) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (26134549/67108864:ℚ) (2243133016887,2243133016913) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (49362923/67108864:ℚ) (6146094826316,6146094826339) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw60,pw61,pw62,pw63]⟩

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt13 pt10 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw64 := cornerPower qLo qHi (15417177/67108864:ℚ) (971774576548,971774576566) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (43303079/67108864:ℚ) (4993939484613,4993939484640) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32194393/67108864:ℚ) (3121745707949,3121745707976) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw64,pw65,pw66,pw65]⟩

private def pw67 := cornerPower qLo qHi (4771717/16777216:ℚ) (1363134805633,1363134805655) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (12005499/16777216:ℚ) (5883585341584,5883585341608) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (6868869/16777216:ℚ) (2428267928995,2428267929021) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (9908347/16777216:ℚ) (4339997264430,4339997264458) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw67,pw68,pw69,pw70]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw71 := cornerPower qLo qHi (34504045/134217728:ℚ) (1161361503809,1161361503829) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (91325075/134217728:ℚ) (5432038203724,5432038203749) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (59669869/134217728:ℚ) (2766982077576,2766982077603) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (82936467/134217728:ℚ) (4662736162379,4662736162406) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (39161573/134217728:ℚ) (1419465031914,1419465031935) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (86667547/134217728:ℚ) (4999551179789,4999551179816) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (47550181/134217728:ℚ) (1930742832829,1930742832853) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (95056155/134217728:ℚ) (5787961578523,5787961578548) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw54,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw80.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw80 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt15 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def pw81 := cornerPower qLo qHi (1338477/4194304:ℚ) (1635991147970,1635991147993) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (2855827/4194304:ℚ) (5437826725848,5437826725874) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw81,pw82,pw81,pw82]⟩

private def gap7Cap : ℚ := pw79.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_leaf box_001111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw83 := cornerPower qLo qHi (171645/8388608:ℚ) (21033194135,21033194139) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (4365949/8388608:ℚ) (3552113356010,3552113356037) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (12411267/8388608:ℚ) (18605599850930,18605599851011) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw83,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (4012981/16777216:ℚ) (1035947199101,1035947199119) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (4375627/16777216:ℚ) (1188200464194,1188200464214) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (21152843/16777216:ℚ) (14438585638170,14438585638209) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw86,pw87,pw86,pw88]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw89 := cornerPower qLo qHi (1336027/8388608:ℚ) (543749130142,543749130156) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (15441189/8388608:ℚ) (26302712747176,26302712747350) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw89,pw89,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (6341745/16777216:ℚ) (2139615411592,2139615411618) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (2046863/16777216:ℚ) (356392810733,356392810744) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (27212687/16777216:ℚ) (21524040426574,21524040426688) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw91,pw92,pw92,pw93]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw94 := cornerPower qLo qHi (11695653/33554432:ℚ) (1881578658559,1881578658584) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (13470171/33554432:ℚ) (2353735531605,2353735531631) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (3307045/33554432:ℚ) (254118757607,254118757616) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (38635995/33554432:ℚ) (12504507911617,12504507911639) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw94,pw95,pw96,pw97]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt10 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw98 := cornerPower qLo qHi (9366889/33554432:ℚ) (1323383969515,1323383969536) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (15798935/33554432:ℚ) (3030566171821,3030566171848) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (32576151/33554432:ℚ) (9541859955575,9541859955581) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw98,pw99,pw98,pw100]⟩

private def pw101 := cornerPower qLo qHi (22403469/67108864:ℚ) (1757201032101,1757201032124) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (36316787/67108864:ℚ) (3778627993154,3778627993182) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (14014861/67108864:ℚ) (835454158478,835454158495) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (61482611/67108864:ℚ) (8704176806675,8704176806686) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw101,pw102,pw103,pw104]⟩

private def gap10Cap : ℚ := pw30.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt15 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw105 := cornerPower qLo qHi (20074705/67108864:ℚ) (1476632663223,1476632663245) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (38645551/67108864:ℚ) (4169803408268,4169803408296) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (55422767/67108864:ℚ) (7384188903563,7384188903581) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw105,pw106,pw105,pw107]⟩

private def pw108 := cornerPower qLo qHi (43819101/134217728:ℚ) (1696196469653,1696196469676) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (82010019/134217728:ℚ) (4580452824847,4580452824874) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (35430493/134217728:ℚ) (1211172164156,1211172164176) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (107175843/134217728:ℚ) (7000492572898,7000492572918) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw108,pw109,pw110,pw111]⟩

private def gap11Cap : ℚ := pw54.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt19 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def pw112 := cornerPower qLo qHi (5936099/16777216:ℚ) (1926793554375,1926793554399) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (10841117/16777216:ℚ) (5005165200625,5005165200652) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3838947/16777216:ℚ) (965648761738,965648761757) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (12938269/16777216:ℚ) (6624405910420,6624405910442) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw112,pw113,pw114,pw115]⟩

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_leaf box_011010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt20 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw116 := cornerPower qLo qHi (3259145/8388608:ℚ) (2234787543110,2234787543135) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (5129463/8388608:ℚ) (4585888407650,4585888407677) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1161993/8388608:ℚ) (435844195917,435844195929) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (7226615/8388608:ℚ) (7895248096752,7895248096768) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw116,pw117,pw118,pw119]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw55.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt30 pt27 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw120 := cornerPower qLo qHi (480167/1048576:ℚ) (2899804155425,2899804155452) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (568409/1048576:ℚ) (3788756627258,3788756627285) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (44121/1048576:ℚ) (65942226988,65942226993) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1092697/1048576:ℚ) (10675066057219,10675066057226) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw120,pw121,pw122,pw123]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt31 pt25 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw124 := cornerPower qLo qHi (16353181/33554432:ℚ) (3200793697824,3200793697852) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (8812643/33554432:ℚ) (1201438338601,1201438338622) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (50755683/33554432:ℚ) (19269608615561,19269608615649) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw124,pw125,pw125,pw126]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt25 pt24 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw127 := cornerPower qLo qHi (2502859/4194304:ℚ) (4411782850476,4411782850503) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1691445/4194304:ℚ) (2370759948686,2370759948711) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (5885749/4194304:ℚ) (17108592705578,17108592705643) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw127,pw128,pw128,pw129]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw130 := cornerPower qLo qHi (5062451/33554432:ℚ) (499032859270,499032859283) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (36880589/33554432:ℚ) (11616076730930,11616076730944) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (30228275/33554432:ℚ) (8475070209449,8475070209461) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw130,pw131,pw132,pw130]⟩

private def pw133 := cornerPower qLo qHi (9719979/33554432:ℚ) (1403318150200,1403318150222) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (32223061/33554432:ℚ) (9378458236484,9378458236491) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (18108587/33554432:ℚ) (3762214045371,3762214045399) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (7057237/33554432:ℚ) (844885421531,844885421548) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw133,pw134,pw135,pw136]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt35 pt9 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw137 := cornerPower qLo qHi (4366071/16777216:ℚ) (1184090226131,1184090226151) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (20799753/16777216:ℚ) (14058457633801,14058457633836) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (12754679/16777216:ℚ) (6476041739246,6476041739268) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw137,pw138,pw139,pw137]⟩

private def pw140 := cornerPower qLo qHi (6694835/16777216:ℚ) (2331479670268,2331479670294) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (18470989/16777216:ℚ) (11646737462171,11646737462186) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1693773/16777216:ℚ) (263992634493,263992634502) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw140,pw141,pw140,pw142]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw143 := cornerPower qLo qHi (15770267/67108864:ℚ) (1007284965517,1007284965535) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (59727205/67108864:ℚ) (8313591875844,8313591875857) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (40936091/67108864:ℚ) (4568256956942,4568256956969) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (17784165/67108864:ℚ) (1218648815125,1218648815145) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (20427795/67108864:ℚ) (1518008880899,1518008880921) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (55069677/67108864:ℚ) (7309765712355,7309765712373) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (28816403/67108864:ℚ) (2618765918931,2618765918958) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (29903853/67108864:ℚ) (2777119540877,2777119540904) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw147,pw148,pw149,pw150]⟩

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt39 pt14 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw151 := cornerPower qLo qHi (12048743/33554432:ℚ) (1972403485108,1972403485133) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (29894297/33554432:ℚ) (8327139295317,8327139295330) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (13117081/33554432:ℚ) (2256699230733,2256699230759) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw151,pw152,pw151,pw153]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt36 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def pw154 := cornerPower qLo qHi (37185899/134217728:ℚ) (1307650912415,1307650912436) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (105420437/134217728:ℚ) (6819634449720,6819634449741) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (62351723/134217728:ℚ) (2966665827091,2966665827118) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (63477397/134217728:ℚ) (3052002032223,3052002032251) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (41843427/134217728:ℚ) (1576592667495,1576592667518) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (100762909/134217728:ℚ) (6348302446478,6348302446501) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (50232035/134217728:ℚ) (2106162451813,2106162451838) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (75597085/134217728:ℚ) (4025883357616,4025883357644) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw158,pw159,pw160,pw161]⟩

private def gap14Cap : ℚ := pw79.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_leaf box_100101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt42 pt17 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw162 := cornerPower qLo qHi (22756559/67108864:ℚ) (1801297480706,1801297480729) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (52740913/67108864:ℚ) (6825929798420,6825929798441) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (35963697/67108864:ℚ) (3720565896269,3720565896297) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw162,pw163,pw162,pw164]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw80.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw80 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_leaf box_100101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt40 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw165 := cornerPower qLo qHi (80017163/268435456:ℚ) (1468431851230,1468431851252) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (196806901/268435456:ℚ) (6114314293962,6114314293985) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (105182987/268435456:ℚ) (2265101500998,2265101501024) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (154863861/268435456:ℚ) (4181851740880,4181851740907) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw30,pw79,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (10125625/33554432:ℚ) (1497268021709,1497268021731) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (23428807/33554432:ℚ) (5659086063339,5659086063364) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (12222777/33554432:ℚ) (2017749002083,2017749002108) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (21331655/33554432:ℚ) (4877504878613,4877504878639) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw54,pw15,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (84674691/268435456:ℚ) (1606190567867,1606190567890) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (192149373/268435456:ℚ) (5886565861311,5886565861335) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (93063299/268435456:ℚ) (1865605776450,1865605776474) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (166983549/268435456:ℚ) (4712315043062,4712315043088) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw54,pw79,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap16Cap : ℚ := pw177.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101000 : CornerCheck form profiles criticalQ box_10010101000 :=
  cornerCheck_leaf box_10010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw178 := cornerPower qLo qHi (44172191/134217728:ℚ) (1717910393009,1717910393032) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (98434145/134217728:ℚ) (6117337422443,6117337422466) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (81656929/134217728:ℚ) (4549235308403,4549235308431) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw178,pw179,pw178,pw180]⟩

private def pw181 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw181.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw181 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101001 : CornerCheck form profiles criticalQ box_10010101001 :=
  cornerCheck_leaf box_10010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt43 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def pw182 := cornerPower qLo qHi (89332219/268435456:ℚ) (1748455502042,1748455502066) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (187491845/268435456:ℚ) (5662024100519,5662024100544) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (80943611/268435456:ℚ) (1495469974918,1495469974940) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (179103237/268435456:ℚ) (5265799598201,5265799598227) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw79,![pw182,pw183,pw184,pw185]⟩

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_leaf box_10010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt20 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def pw186 := cornerPower qLo qHi (46500955/134217728:ℚ) (1863655630217,1863655630241) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (96105381/134217728:ℚ) (5889546938110,5889546938134) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (38112347/134217728:ℚ) (1359662009202,1359662009223) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (87716773/134217728:ℚ) (5095822086032,5095822086058) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw54,![pw186,pw187,pw188,pw189]⟩

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_leaf box_10010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def box_10010101100 : RayRectangle := box_1001010110.half true false

private def pw190 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (87356545/268435456:ℚ) (1687564425986,1687564426009) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (206244735/268435456:ℚ) (6585517900756,6585517900778) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (95745153/268435456:ℚ) (1951532129298,1951532129322) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (147524479/268435456:ℚ) (3872113895378,3872113895406) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw30,pw190,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (92014073/268435456:ℚ) (1832378652290,1832378652313) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (201587207/268435456:ℚ) (6351367761812,6351367761834) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (83625465/268435456:ℚ) (1574760021370,1574760021392) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (159644167/268435456:ℚ) (4388285227837,4388285227864) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw54,pw190,![pw195,pw196,pw197,pw198]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw80.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw80 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101100 : CornerCheck form profiles criticalQ box_10010101100 :=
  cornerCheck_leaf box_10010101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt51 pt48 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_10010101101 : RayRectangle := box_1001010110.half true true

private def pw199 := cornerPower qLo qHi (23920941/67108864:ℚ) (1949549292361,1949549292386) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (51576531/67108864:ℚ) (6588624994952,6588624994974) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (19726637/67108864:ℚ) (1436259475924,1436259475945) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (38993619/67108864:ℚ) (4229484986489,4229484986517) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw54,pw30,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw203.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw203 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101101 : CornerCheck form profiles criticalQ box_10010101101 :=
  cornerCheck_leaf box_10010101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt44 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_split box_1001010110 true check_10010101100 check_10010101101

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def box_100101011100 : RayRectangle := box_10010101110.half true false

private def pw204 := cornerPower qLo qHi (45336573/134217728:ℚ) (1790235573769,1790235573793) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (97269763/134217728:ℚ) (6003043406306,6003043406330) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (41142269/134217728:ℚ) (1534926032035,1534926032058) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (84686851/134217728:ℚ) (4819668523990,4819668524017) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw79,pw54,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (94342837/268435456:ℚ) (1906423922246,1906423922271) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (199258443/268435456:ℚ) (6235469605349,6235469605372) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (77565621/268435456:ℚ) (1397767087031,1397767087052) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (165704011/268435456:ℚ) (4655212250571,4655212250598) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw79,pw190,![pw208,pw209,pw210,pw211]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw181.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw181 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011100 : CornerCheck form profiles criticalQ box_100101011100 :=
  cornerCheck_leaf box_100101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt52 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_100101011101 : RayRectangle := box_10010101110.half true true

private def box_1001010111010 : RayRectangle := box_100101011101.half false false

private def pw212 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (93178455/268435456:ℚ) (1869265970568,1869265970592) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (200422825/268435456:ℚ) (6293320215793,6293320215816) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (80595543/268435456:ℚ) (1485290360518,1485290360540) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (162674089/268435456:ℚ) (4521021650975,4521021651002) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw212,pw190,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (48424073/134217728:ℚ) (1987284858376,1987284858401) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (102570871/134217728:ℚ) (6529784125903,6529784125925) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (37938313/134217728:ℚ) (1349834633102,1349834633123) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (79502199/134217728:ℚ) (4360444899385,4360444899412) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw212,pw30,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw222 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-3/64:ℚ) pw222.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw222 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111010 : CornerCheck form profiles criticalQ box_1001010111010 :=
  cornerCheck_leaf box_1001010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1001010111011 : RayRectangle := box_100101011101.half false true

private def pw223 := cornerPower qLo qHi (6125783/16777216:ℚ) (2025286753452,2025286753477) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (12748585/16777216:ℚ) (6471138299426,6471138299448) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4552919/16777216:ℚ) (1265405550520,1265405550540) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (10127145/16777216:ℚ) (4492872826164,4492872826191) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw79,pw30,![pw223,pw224,pw225,pw226]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (-3/64:ℚ) (-1/32:ℚ) pw181.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw181 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111011 : CornerCheck form profiles criticalQ box_1001010111011 :=
  cornerCheck_leaf box_1001010111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt55 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_100101011101 : CornerCheck form profiles criticalQ box_100101011101 :=
  cornerCheck_split box_100101011101 false check_1001010111010 check_1001010111011

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_split box_10010101110 true check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw227 := cornerPower qLo qHi (96671601/268435456:ℚ) (1981546184367,1981546184391) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (196929679/268435456:ℚ) (6120361102416,6120361102439) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (71505777/268435456:ℚ) (1228686331583,1228686331604) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (171763855/268435456:ℚ) (4927911877582,4927911877608) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw190,![pw227,pw228,pw229,pw230]⟩

private def gap23Cap : ℚ := pw177.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011110 : CornerCheck form profiles criticalQ box_100101011110 :=
  cornerCheck_leaf box_100101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt50 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw231 := cornerPower qLo qHi (95507219/268435456:ℚ) (1943851115943,1943851115967) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (198094061/268435456:ℚ) (6177816407297,6177816407320) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (74535699/268435456:ℚ) (1312221414312,1312221414333) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (168733933/268435456:ℚ) (4790845930364,4790845930391) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw177,pw190,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (49588455/134217728:ℚ) (2063553659786,2063553659811) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (101406489/134217728:ℚ) (6412687976849,6412687976871) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (34908391/134217728:ℚ) (1183006283712,1183006283732) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (82532121/134217728:ℚ) (4626757309831,4626757309858) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw177,pw30,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap24Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw239.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw239 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111110 : CornerCheck form profiles criticalQ box_1001010111110 :=
  cornerCheck_leaf box_1001010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private def pw240 := cornerPower qLo qHi (25085323/67108864:ℚ) (2102084281546,2102084281571) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (50412149/67108864:ℚ) (6354433623242,6354433623264) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (16696715/67108864:ℚ) (1102672955275,1102672955295) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (42023541/67108864:ℚ) (4762087192642,4762087192669) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw240,pw241,pw242,pw243]⟩

private def gap25Cap : ℚ := pw221.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw221 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111111 : CornerCheck form profiles criticalQ box_1001010111111 :=
  cornerCheck_leaf box_1001010111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_100101011111 : CornerCheck form profiles criticalQ box_100101011111 :=
  cornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def box_100101100 : RayRectangle := box_10010110.half true false

private def pw244 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (44525281/134217728:ℚ) (1739726086849,1739726086872) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (114858271/134217728:ℚ) (7812338944659,7812338944675) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (52913889/134217728:ℚ) (2287148904263,2287148904289) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (56138015/134217728:ℚ) (2511932464291,2511932464317) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw244,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (49182809/134217728:ℚ) (2036862965473,2036862965498) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (110200743/134217728:ℚ) (7316224355232,7316224355250) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (40794201/134217728:ℚ) (1514395269631,1514395269653) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (68257703/134217728:ℚ) (3424228546297,3424228546325) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw30,pw244,![pw249,pw250,pw251,pw252]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw55.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101100 : CornerCheck form profiles criticalQ box_100101100 :=
  cornerCheck_leaf box_100101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt63 pt44 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_100101101 : RayRectangle := box_10010110.half true true

private def pw253 := cornerPower qLo qHi (13213125/33554432:ℚ) (2282944670148,2282944670173) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (28729915/33554432:ℚ) (7818958003377,7818958003393) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (9018821/33554432:ℚ) (1246293127684,1246293127705) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (16147003/33554432:ℚ) (3137068749203,3137068749230) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw257.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw257 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101101 : CornerCheck form profiles criticalQ box_100101101 :=
  cornerCheck_leaf box_100101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt41 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_split box_10010110 true check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def box_10010111000 : RayRectangle := box_1001011100.half false false

private def pw258 := cornerPower qLo qHi (11669375/33554432:ℚ) (1874882532461,1874882532485) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (26079361/33554432:ℚ) (6706890033854,6706890033875) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (10620799/33554432:ℚ) (1614969415696,1614969415719) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (18739329/33554432:ℚ) (3972016611288,3972016611315) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw190,pw30,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (50347191/134217728:ℚ) (2113820316072,2113820316097) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (109036361/134217728:ℚ) (7194080735173,7194080735192) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (37764279/134217728:ℚ) (1340033592420,1340033592441) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (71287625/134217728:ℚ) (3668251145136,3668251145164) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw190,pw244,![pw262,pw263,pw264,pw265]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-3/32:ℚ) pw203.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw203 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010111000 : CornerCheck form profiles criticalQ box_10010111000 :=
  cornerCheck_leaf box_10010111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt64 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_10010111001 : RayRectangle := box_1001011100.half false true

private def pw266 := cornerPower qLo qHi (51511573/134217728:ℚ) (2191825921644,2191825921669) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (107871979/134217728:ℚ) (7072697744357,7072697744376) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (34734357/134217728:ℚ) (1173672104253,1173672104273) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (74317547/134217728:ℚ) (3918418138569,3918418138597) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw54,pw244,![pw266,pw267,pw268,pw269]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (-3/32:ℚ) (-1/16:ℚ) pw80.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw80 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010111001 : CornerCheck form profiles criticalQ box_10010111001 :=
  cornerCheck_leaf box_10010111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt53 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1001011100 : CornerCheck form profiles criticalQ box_1001011100 :=
  cornerCheck_split box_1001011100 false check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half true true

private def pw270 := cornerPower qLo qHi (3448829/8388608:ℚ) (2444418530066,2444418530092) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (7036931/8388608:ℚ) (7569320391749,7569320391767) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (1875965/8388608:ℚ) (931187418324,931187418342) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (4415491/8388608:ℚ) (3616210315353,3616210315381) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw270,pw271,pw272,pw273]⟩

private theorem check_1001011101 : CornerCheck form profiles criticalQ box_1001011101 :=
  cornerCheck_leaf box_1001011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt65 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def box_100101111000 : RayRectangle := box_10010111100.half true false

private def box_1001011110000 : RayRectangle := box_100101111000.half false false

private def pw274 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (99353455/268435456:ℚ) (2069378789580,2069378789605) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (211025041/268435456:ℚ) (6829078276636,6829078276657) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (74187631/268435456:ℚ) (1302522303579,1302522303600) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (152304785/268435456:ℚ) (4072855437092,4072855437119) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw54,pw274,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (100517837/268435456:ℚ) (2107949284403,2107949284428) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (209860659/268435456:ℚ) (6769451602113,6769451602134) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (71157709/268435456:ℚ) (1219220390015,1219220390036) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (155334707/268435456:ℚ) (4202021573354,4202021573382) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw212,pw274,![pw279,pw280,pw281,pw282]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (5/32:ℚ) pw55.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011110000 : CornerCheck form profiles criticalQ box_1001011110000 :=
  cornerCheck_leaf box_1001011110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt70 pt57 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1001011110001 : RayRectangle := box_100101111000.half false true

private def pw283 := cornerPower qLo qHi (101682219/268435456:ℚ) (2146782028759,2146782028784) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (208696277/268435456:ℚ) (6710018137795,6710018137816) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (68127787/268435456:ℚ) (1137968159797,1137968159817) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (158364629/268435456:ℚ) (4332670020425,4332670020452) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw79,pw274,![pw283,pw284,pw285,pw286]⟩

private theorem check_1001011110001 : CornerCheck form profiles criticalQ box_1001011110001 :=
  cornerCheck_leaf box_1001011110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt71 pt58 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_100101111000 : CornerCheck form profiles criticalQ box_100101111000 :=
  cornerCheck_split box_100101111000 false check_1001011110000 check_1001011110001

private def box_100101111001 : RayRectangle := box_10010111100.half true true

private def box_1001011110010 : RayRectangle := box_100101111001.half false false

private def pw287 := cornerPower qLo qHi (13023441/33554432:ℚ) (2231218713493,2231218713519) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (26822447/33554432:ℚ) (7012292544445,7012292544465) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (8304849/33554432:ℚ) (1093578518528,1093578518547) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (18958127/33554432:ℚ) (4045772645866,4045772645894) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw212,pw244,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (5/32:ℚ) (3/16:ℚ) pw291.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw291 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011110010 : CornerCheck form profiles criticalQ box_1001011110010 :=
  cornerCheck_leaf box_1001011110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt68 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1001011110011 : RayRectangle := box_100101111001.half false true

private def pw292 := cornerPower qLo qHi (52675955/134217728:ℚ) (2270869880833,2270869880859) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (106707597/134217728:ℚ) (6952078779767,6952078779787) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (31704435/134217728:ℚ) (1015593855492,1015593855510) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (77347469/134217728:ℚ) (4174624247067,4174624247094) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw79,pw244,![pw292,pw293,pw294,pw295]⟩

private theorem check_1001011110011 : CornerCheck form profiles criticalQ box_1001011110011 :=
  cornerCheck_leaf box_1001011110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt73 pt72 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_100101111001 : CornerCheck form profiles criticalQ box_100101111001 :=
  cornerCheck_split box_100101111001 false check_1001011110010 check_1001011110011

private theorem check_10010111100 : CornerCheck form profiles criticalQ box_10010111100 :=
  cornerCheck_split box_10010111100 true check_100101111000 check_100101111001

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private def box_100101111010 : RayRectangle := box_10010111101.half true false

private def box_1001011110100 : RayRectangle := box_100101111010.half false false

private def pw296 := cornerPower qLo qHi (102846601/268435456:ℚ) (2185875772024,2185875772049) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (207531895/268435456:ℚ) (6650778330360,6650778330381) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (65097865/268435456:ℚ) (1058802982798,1058802982817) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (161394551/268435456:ℚ) (4464788940089,4464788940117) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw177,pw274,![pw296,pw297,pw298,pw299]⟩

private theorem check_1001011110100 : CornerCheck form profiles criticalQ box_1001011110100 :=
  cornerCheck_leaf box_1001011110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt72 pt61 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1001011110101 : RayRectangle := box_100101111010.half false true

private def pw300 := cornerPower qLo qHi (104010983/268435456:ℚ) (2225229283677,2225229283702) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (206367513/268435456:ℚ) (6591732630025,6591732630047) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (62067943/268435456:ℚ) (981764659663,981764659682) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (164424473/268435456:ℚ) (4598366810412,4598366810439) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw274,![pw300,pw301,pw302,pw303]⟩

private theorem check_1001011110101 : CornerCheck form profiles criticalQ box_1001011110101 :=
  cornerCheck_leaf box_1001011110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt75 pt62 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_100101111010 : CornerCheck form profiles criticalQ box_100101111010 :=
  cornerCheck_split box_100101111010 false check_1001011110100 check_1001011110101

private def box_100101111011 : RayRectangle := box_10010111101.half true true

private def box_1001011110110 : RayRectangle := box_100101111011.half false false

private def pw304 := cornerPower qLo qHi (26629073/67108864:ℚ) (2310778234576,2310778234602) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (53062703/67108864:ℚ) (6892056883124,6892056883144) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (15094737/67108864:ℚ) (939759390740,939759390758) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (39431215/67108864:ℚ) (4304960700565,4304960700593) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw177,pw244,![pw304,pw305,pw306,pw307]⟩

private theorem check_1001011110110 : CornerCheck form profiles criticalQ box_1001011110110 :=
  cornerCheck_leaf box_1001011110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt74 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1001011110111 : RayRectangle := box_100101111011.half false true

private def pw308 := cornerPower qLo qHi (53840337/134217728:ℚ) (2350942604086,2350942604112) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (105543215/134217728:ℚ) (6832227290676,6832227290696) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (28674513/134217728:ℚ) (866119291977,866119291994) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (80377391/134217728:ℚ) (4436770099467,4436770099494) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw244,![pw308,pw309,pw310,pw311]⟩

private theorem check_1001011110111 : CornerCheck form profiles criticalQ box_1001011110111 :=
  cornerCheck_leaf box_1001011110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt77 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_100101111011 : CornerCheck form profiles criticalQ box_100101111011 :=
  cornerCheck_split box_100101111011 false check_1001011110110 check_1001011110111

private theorem check_10010111101 : CornerCheck form profiles criticalQ box_10010111101 :=
  cornerCheck_split box_10010111101 true check_100101111010 check_100101111011

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def box_10010111110 : RayRectangle := box_1001011111.half false false

private def pw312 := cornerPower qLo qHi (28172823/67108864:ℚ) (2526673615628,2526673615654) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (55713257/67108864:ℚ) (7445625840217,7445625840235) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (13492759/67108864:ℚ) (786664792348,786664792364) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (36838889/67108864:ℚ) (3865088895585,3865088895613) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw79,pw13,![pw312,pw313,pw314,pw315]⟩

private theorem check_10010111110 : CornerCheck form profiles criticalQ box_10010111110 :=
  cornerCheck_leaf box_10010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt74 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_10010111111 : RayRectangle := box_1001011111.half false true

private def box_100101111110 : RayRectangle := box_10010111111.half false false

private def pw316 := cornerPower qLo qHi (56927837/134217728:ℚ) (2568176844304,2568176844330) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (110844323/134217728:ℚ) (7384061040135,7384061040153) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (25470557/134217728:ℚ) (717826244649,717826244664) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (75192739/134217728:ℚ) (3991807418243,3991807418270) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw177,pw13,![pw316,pw317,pw318,pw319]⟩

private theorem check_100101111110 : CornerCheck form profiles criticalQ box_100101111110 :=
  cornerCheck_leaf box_100101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_100101111111 : RayRectangle := box_10010111111.half false true

private def pw320 := cornerPower qLo qHi (14377507/33554432:ℚ) (2609929105335,2609929105361) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (27565533/33554432:ℚ) (7322685103079,7322685103097) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (5988899/33554432:ℚ) (651342570720,651342570735) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (19176925/33554432:ℚ) (4120028308896,4120028308924) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw320,pw321,pw322,pw323]⟩

private theorem check_100101111111 : CornerCheck form profiles criticalQ box_100101111111 :=
  cornerCheck_leaf box_100101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt80 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_10010111111 : CornerCheck form profiles criticalQ box_10010111111 :=
  cornerCheck_split box_10010111111 false check_100101111110 check_100101111111

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_split box_1001011111 false check_10010111110 check_10010111111

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw324 := cornerPower qLo qHi (7859217/16777216:ℚ) (3006128036831,3006128036859) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (17306607/16777216:ℚ) (10504717338735,10504717338742) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (3664913/16777216:ℚ) (897190477155,897190477173) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (4723695/16777216:ℚ) (1341455700967,1341455700988) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw324,pw325,pw326,pw327]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt38 pt41 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw328 := cornerPower qLo qHi (131897/262144:ℚ) (3366648335447,3366648335474) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (261319/262144:ℚ) (9950165179035,9950165179039) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (33593/262144:ℚ) (385258310750,385258310761) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (97479/262144:ℚ) (2084751874179,2084751874204) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw328,pw329,pw330,pw331]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt82 pt65 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw332 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (30095941/67108864:ℚ) (2805446574534,2805446574561) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (62178747/67108864:ℚ) (8860895964821,8860895964831) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (13318725/67108864:ℚ) (770643497480,770643497497) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (28624315/67108864:ℚ) (2591152015557,2591152015583) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw30,pw332,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (31260323/67108864:ℚ) (2979414700601,2979414700629) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (61014365/67108864:ℚ) (8599343575870,8599343575882) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (10288803/67108864:ℚ) (511897146745,511897146758) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (31654237/67108864:ℚ) (3039139241538,3039139241565) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw54,pw332,![pw337,pw338,pw339,pw340]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw31.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt84 pt69 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half true false

private def pw341 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (58850955/134217728:ℚ) (2707036323488,2707036323515) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (117309813/134217728:ℚ) (8078271798796,8078271798811) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (25296523/134217728:ℚ) (710067983845,710067983861) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (66978165/134217728:ℚ) (3323049794524,3323049794552) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw54,pw341,![pw342,pw343,pw344,pw345]⟩

private def pw346 := cornerPower qLo qHi (61179719/134217728:ℚ) (2878770097532,2878770097559) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (114981049/134217728:ℚ) (7825579130751,7825579130767) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (19236679/134217728:ℚ) (460043795996,460043796009) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (73038009/134217728:ℚ) (3812029850180,3812029850207) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw341,![pw346,pw347,pw348,pw349]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw31.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111010 : CornerCheck form profiles criticalQ box_1001111010 :=
  cornerCheck_leaf box_1001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt86 pt81 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1001111011 : RayRectangle := box_100111101.half true true

private def pw350 := cornerPower qLo qHi (32424705/67108864:ℚ) (3157215585717,3157215585744) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (59849983/67108864:ℚ) (8340694854094,8340694854108) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (7258881/67108864:ℚ) (294488633831,294488633841) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (34684159/67108864:ℚ) (3512954540411,3512954540439) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw15,pw332,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap34Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw354.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw354 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111011 : CornerCheck form profiles criticalQ box_1001111011 :=
  cornerCheck_leaf box_1001111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt85 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_split box_100111101 true check_1001111010 check_1001111011

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw355 := cornerPower qLo qHi (9023599/16777216:ℚ) (3742019343008,3742019343036) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (16142225/16777216:ℚ) (9406792770164,9406792770171) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (634991/16777216:ℚ) (55751798952,55751798957) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (7753617/16777216:ℚ) (2942360770080,2942360770107) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw359.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw359 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt83 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw360 := cornerPower qLo qHi (4017881/8388608:ℚ) (3113858346234,3113858346261) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (12759335/8388608:ℚ) (19439367116888,19439367116978) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw360,pw361,pw360,pw360]⟩

private def pw362 := cornerPower qLo qHi (5182263/8388608:ℚ) (4660931062336,4660931062363) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (11594953/8388608:ℚ) (16703696471303,16703696471364) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (987959/8388608:ℚ) (337013683253,337013683263) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw362,pw363,pw364,pw364]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt90 pt38 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw365 := cornerPower qLo qHi (2882227/4194304:ℚ) (5517715828657,5517715828682) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (5506381/4194304:ℚ) (15394040948836,15394040948883) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (263501/4194304:ℚ) (124471239714,124471239721) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw365,pw366,pw367,pw367]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt91 pt82 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw368 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (19388125/33554432:ℚ) (4192177041297,4192177041324) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (39332131/33554432:ℚ) (12863483252775,12863483252800) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (2610909/33554432:ℚ) (174720115202,174720115209) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (5777699/33554432:ℚ) (615313732501,615313732515) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw13,pw368,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (20552507/33554432:ℚ) (4598171025089,4598171025116) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (38167749/33554432:ℚ) (12265163776402,12265163776422) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (419013/33554432:ℚ) (9615865623,9615865627) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (8807621/33554432:ℚ) (1200353366398,1200353366419) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw30,pw368,![pw373,pw374,pw375,pw376]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt93 pt83 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def pw377 := cornerPower qLo qHi (21716889/33554432:ℚ) (5017850543613,5017850543639) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (37003367/33554432:ℚ) (11677428012352,11677428012367) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (3448935/33554432:ℚ) (271615289818,271615289828) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (11837543/33554432:ℚ) (1917886833148,1917886833172) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw15,pw368,![pw377,pw378,pw379,pw380]⟩

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_leaf box_1011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt94 pt89 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def pw381 := cornerPower qLo qHi (6346645/8388608:ℚ) (6426708748068,6426708748090) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (10430571/8388608:ℚ) (14124278506190,14124278506226) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (2041963/8388608:ℚ) (1065124539993,1065124540012) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw381,pw382,pw383,pw383]⟩

private def pw384 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw384.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw384 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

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

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def pw385 := cornerPower qLo qHi (11290007/33554432:ℚ) (1779198836125,1779198836149) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (22264425/33554432:ℚ) (5219841348572,5219841348598) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (9192855/33554432:ℚ) (1284625112227,1284625112247) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (24361577/33554432:ℚ) (6020321605158,6020321605182) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw54,pw15,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (48829719/134217728:ℚ) (2013734910641,2013734910666) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (93776617/134217728:ℚ) (5664962700475,5664962700499) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (32052503/134217728:ℚ) (1033322409878,1033322409897) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw389,pw390,pw391,pw390]⟩

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_leaf box_1100000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt50 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw392 := cornerPower qLo qHi (51158483/134217728:ℚ) (2168061170871,2168061170896) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (91447853/134217728:ℚ) (5443617523017,5443617523042) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (25992659/134217728:ℚ) (741287104607,741287104623) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (99836461/134217728:ℚ) (6256039782051,6256039782074) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw392,pw393,pw394,pw395]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt98 pt30 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def pw396 := cornerPower qLo qHi (47665337/134217728:ℚ) (1938159097649,1938159097674) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (94940999/134217728:ℚ) (5776852014310,5776852014335) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (35082425/134217728:ℚ) (1192367724257,1192367724277) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (90746695/134217728:ℚ) (5377613118121,5377613118146) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw79,pw54,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (99000365/268435456:ℚ) (2057734592503,2057734592528) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (194600915/268435456:ℚ) (6006046115409,6006046115433) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (65445933/268435456:ℚ) (1067789877243,1067789877262) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (177823699/268435456:ℚ) (5206298668509,5206298668535) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw79,pw190,![pw400,pw401,pw402,pw403]⟩

private theorem check_110000001000 : CornerCheck form profiles criticalQ box_110000001000 :=
  cornerCheck_leaf box_110000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt59 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def pw404 := cornerPower qLo qHi (12833757/33554432:ℚ) (2179931594180,2179931594206) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (24914979/33554432:ℚ) (6238514702237,6238514702260) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (7590877/33554432:ℚ) (948360318019,948360318037) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (21769251/33554432:ℚ) (5037039943165,5037039943191) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw79,pw30,![pw404,pw405,pw406,pw407]⟩

private theorem check_110000001001 : CornerCheck form profiles criticalQ box_110000001001 :=
  cornerCheck_leaf box_110000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt62 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw408 := cornerPower qLo qHi (26249705/67108864:ℚ) (2258818741213,2258818741238) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (49247767/67108864:ℚ) (6123385333809,6123385333832) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (13666793/67108864:ℚ) (802807428041,802807428057) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (45053463/67108864:ℚ) (5317647322420,5317647322446) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw54,pw30,![pw408,pw409,pw410,pw411]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt102 pt98 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw412 := cornerPower qLo qHi (27414087/67108864:ℚ) (2419674293303,2419674293329) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (48083385/67108864:ℚ) (5895510762633,5895510762657) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (10636871/67108864:ℚ) (539614854176,539614854190) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw412,pw413,pw414,pw413]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt103 pt99 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw415 := cornerPower qLo qHi (55816011/134217728:ℚ) (2489134221366,2489134221393) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (86790325/134217728:ℚ) (5010781546437,5010781546464) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (13872971/134217728:ℚ) (274029248484,274029248494) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (111956149/134217728:ℚ) (7501796727785,7501796727802) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw415,pw416,pw417,pw418]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt99 pt31 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw419 := cornerPower qLo qHi (29742851/67108864:ℚ) (2753458559860,2753458559887) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (45754621/67108864:ℚ) (5449410594595,5449410594620) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (4577027/67108864:ℚ) (141782430530,141782430538) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (54143229/67108864:ℚ) (7115818414923,7115818414942) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw419,pw420,pw421,pw422]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def box_11000010000 : RayRectangle := box_1100001000.half false false

private def pw423 := cornerPower qLo qHi (55004719/134217728:ℚ) (2432034797253,2432034797279) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (104378833/134217728:ℚ) (6713146780034,6713146780055) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (25644591/134217728:ℚ) (725615576697,725615576713) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (83407313/134217728:ℚ) (4704761688482,4704761688509) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw79,pw244,![pw423,pw424,pw425,pw426]⟩

private theorem check_11000010000 : CornerCheck form profiles criticalQ box_11000010000 :=
  cornerCheck_leaf box_11000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt78 pt102 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11000010001 : RayRectangle := box_1100001000.half false true

private def pw427 := cornerPower qLo qHi (56169101/134217728:ℚ) (2514137446388,2514137446414) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (103214451/134217728:ℚ) (6594840805909,6594840805930) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (22614669/134217728:ℚ) (594509585927,594509585942) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (86437235/134217728:ℚ) (4978509894577,4978509894603) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw54,pw244,![pw427,pw428,pw429,pw430]⟩

private theorem check_11000010001 : CornerCheck form profiles criticalQ box_11000010001 :=
  cornerCheck_leaf box_11000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt107 pt103 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_split box_1100001000 false check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def box_11000010010 : RayRectangle := box_1100001001.half false false

private def pw431 := cornerPower qLo qHi (29337205/67108864:ℚ) (2694176541544,2694176541570) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (54548875/67108864:ℚ) (7200501474127,7200501474146) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (10462837/67108864:ℚ) (525688575496,525688575509) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (39868811/67108864:ℚ) (4380927984443,4380927984470) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw79,pw13,![pw431,pw432,pw433,pw434]⟩

private theorem check_11000010010 : CornerCheck form profiles criticalQ box_11000010010 :=
  cornerCheck_leaf box_11000010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt81 pt107 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11000010011 : RayRectangle := box_1100001001.half false true

private def pw435 := cornerPower qLo qHi (7479849/16777216:ℚ) (2779407705549,2779407705576) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (13491671/16777216:ℚ) (7079078296745,7079078296764) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (2236969/16777216:ℚ) (410263447029,410263447041) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (10345943/16777216:ℚ) (4647692824131,4647692824158) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw435,pw436,pw437,pw438]⟩

private theorem check_11000010011 : CornerCheck form profiles criticalQ box_11000010011 :=
  cornerCheck_leaf box_11000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt109 pt108 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_split box_1100001001 false check_11000010010 check_11000010011

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw439 := cornerPower qLo qHi (15541889/33554432:ℚ) (2952789469781,2952789469808) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (26401151/33554432:ℚ) (6838526925969,6838526925990) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (2958977/33554432:ℚ) (213051888470,213051888479) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (22206847/33554432:ℚ) (5198462089471,5198462089497) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw439,pw440,pw441,pw442]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt110 pt104 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw443 := cornerPower qLo qHi (16706271/33554432:ℚ) (3311020133730,3311020133757) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (25236769/33554432:ℚ) (6366702528548,6366702528570) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (70945/33554432:ℚ) (576099856,576099859) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw443,pw444,pw445,pw444]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt111 pt106 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw446 := cornerPower qLo qHi (34400379/67108864:ℚ) (3467508041883,3467508041911) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (41097093/67108864:ℚ) (4596766709083,4596766709110) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (7542661/67108864:ℚ) (312943509578,312943509588) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (66262917/67108864:ℚ) (9800943994625,9800943994629) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw446,pw447,pw448,pw449]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt106 pt32 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw450 := cornerPower qLo qHi (19035035/33554432:ℚ) (4071816860075,4071816860102) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (22908005/33554432:ℚ) (5461003558448,5461003558473) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (6130789/33554432:ℚ) (675970200195,675970200211) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (31296613/33554432:ℚ) (8954695852572,8954695852581) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw450,pw451,pw452,pw453]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt112 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def box_1100100000 : RayRectangle := box_110010000.half true false

private def pw454 := cornerPower qLo qHi (63508483/134217728:ℚ) (3054371286864,3054371286891) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (112652285/134217728:ℚ) (7575862721211,7575862721228) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (13176835/134217728:ℚ) (252557192149,252557192158) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (79097853/134217728:ℚ) (4325347346921,4325347346948) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw54,pw341,![pw454,pw455,pw456,pw457]⟩

private theorem check_1100100000 : CornerCheck form profiles criticalQ box_1100100000 :=
  cornerCheck_leaf box_1100100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt87 pt110 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1100100001 : RayRectangle := box_110010000.half true true

private def pw458 := cornerPower qLo qHi (33589087/67108864:ℚ) (3338791476197,3338791476225) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (58685601/67108864:ℚ) (8084973115317,8084973115331) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (4228959/67108864:ℚ) (125077431884,125077431891) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (37714081/67108864:ℚ) (4011634504821,4011634504849) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw54,pw332,![pw458,pw459,pw460,pw461]⟩

private theorem check_1100100001 : CornerCheck form profiles criticalQ box_1100100001 :=
  cornerCheck_leaf box_1100100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_split box_110010000 true check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw462 := cornerPower qLo qHi (34753469/67108864:ℚ) (3524087482242,3524087482270) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (57521219/67108864:ℚ) (7832202326323,7832202326339) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (1199037/67108864:ℚ) (16965594100,16965594103) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (40744003/67108864:ℚ) (4534328309843,4534328309870) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw30,pw332,![pw462,pw463,pw464,pw465]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt116 pt111 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw466 := cornerPower qLo qHi (4802895/8388608:ℚ) (4131835199868,4131835199895) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (7780017/8388608:ℚ) (8874765777523,8874765777533) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (439985/8388608:ℚ) (93507951242,93507951248) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (4634289/8388608:ℚ) (3904311021186,3904311021213) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw466,pw467,pw468,pw469]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt89 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw470 := cornerPower qLo qHi (37082233/67108864:ℚ) (3905633222085,3905633222112) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (55192455/67108864:ℚ) (7335612911742,7335612911760) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (4860807/67108864:ℚ) (155965811436,155965811444) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (46803847/67108864:ℚ) (5648797490794,5648797490819) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw13,pw332,![pw470,pw471,pw472,pw473]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt117 pt112 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw474 := cornerPower qLo qHi (10187981/16777216:ℚ) (4535725556132,4535725556160) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (14977843/16777216:ℚ) (8354258548711,8354258548724) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (2394931/16777216:ℚ) (457119851144,457119851157) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (10783539/16777216:ℚ) (4963097933322,4963097933349) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw474,pw475,pw476,pw477]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt118 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw478 := cornerPower qLo qHi (41739761/67108864:ℚ) (4711219030107,4711219030134) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (50534927/67108864:ℚ) (6378980165884,6378980165906) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (16980495/67108864:ℚ) (1132524375497,1132524375516) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (58923535/67108864:ℚ) (8136989112384,8136989112399) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw3,pw332,![pw478,pw479,pw480,pw481]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt119 pt114 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw482 := cornerPower qLo qHi (39410997/67108864:ℚ) (4301462690327,4301462690355) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (52863691/67108864:ℚ) (6851132623601,6851132623621) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (10920651/67108864:ℚ) (562609893912,562609893926) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw332,pw332,![pw482,pw483,pw484,pw483]⟩

private def pw485 := cornerPower qLo qHi (2692543/4194304:ℚ) (4953350574334,4953350574361) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (3598913/4194304:ℚ) (7845454920230,7845454920245) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (977473/4194304:ℚ) (994085712807,994085712826) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (3074625/4194304:ℚ) (6112792769228,6112792769251) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw332,pw3,![pw485,pw486,pw487,pw488]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt120 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw489 := cornerPower qLo qHi (11352363/16777216:ℚ) (5384396872449,5384396872474) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (13813461/16777216:ℚ) (7348549134455,7348549134473) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (5424853/16777216:ℚ) (1670483888974,1670483888997) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw489,pw490,pw491,pw490]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_leaf box_11001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt121 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def box_1101000 : RayRectangle := box_110100.half true false

private def pw492 := cornerPower qLo qHi (4423527/8388608:ℚ) (3626647050272,3626647050300) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (3965081/8388608:ℚ) (3049251405360,3049251405387) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (1867929/8388608:ℚ) (924873099604,924873099622) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (10256537/8388608:ℚ) (13752587740848,13752587740880) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw368,pw15,![pw492,pw493,pw494,pw495]⟩

private def pw496 := cornerPower qLo qHi (39057907/67108864:ℚ) (4240542364898,4240542364925) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (36439565/67108864:ℚ) (3798895264656,3798895264684) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (19662349/67108864:ℚ) (1428847834236,1428847834257) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (78382605/67108864:ℚ) (12790560108825,12790560108849) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw368,pw30,![pw496,pw497,pw498,pw499]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt113 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half true true

private def pw500 := cornerPower qLo qHi (21363799/33554432:ℚ) (4889159103578,4889159103604) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (20579241/33554432:ℚ) (4607654520032,4607654520059) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (12190633/33554432:ℚ) (2009345082986,2009345083011) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (37356457/33554432:ℚ) (11854528253791,11854528253807) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw368,pw13,![pw500,pw501,pw502,pw503]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt114 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 true check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half false true

private def pw504 := cornerPower qLo qHi (23692563/33554432:ℚ) (5760393866567,5760393866592) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (18250477/33554432:ℚ) (3809043898352,3809043898379) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (43416301/33554432:ℚ) (15043952185703,15043952185747) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw504,pw505,pw505,pw506]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt127 pt34 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw507 := cornerPower qLo qHi (46397289/67108864:ℚ) (5571224623477,5571224623502) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (45877399/67108864:ℚ) (5472605612347,5472605612372) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (29100183/67108864:ℚ) (2659758484557,2659758484583) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (71043223/67108864:ℚ) (10945014977543,10945014977553) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw368,pw332,![pw507,pw508,pw509,pw510]⟩

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_leaf box_1101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt121 pt127 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half true true

private def box_11011010 : RayRectangle := box_1101101.half false false

private def pw511 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (44068525/67108864:ℚ) (5134574075394,5134574075420) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (48206163/67108864:ℚ) (5919388328897,5919388328921) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (23040339/67108864:ℚ) (1837029539519,1837029539543) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (64983379/67108864:ℚ) (9502678418476,9502678418482) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw511,pw332,![pw512,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (5967277/8388608:ℚ) (5828574190312,5828574190336) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (6615635/8388608:ℚ) (6863746887183,6863746887203) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (3469907/8388608:ℚ) (2468139217407,2468139217434) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (7664211/8388608:ℚ) (8666303440134,8666303440145) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw511,pw3,![pw516,pw517,pw518,pw519]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_leaf box_11011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt124 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11011011 : RayRectangle := box_1101101.half false true

private def pw520 := cornerPower qLo qHi (12516745/16777216:ℚ) (6285612620874,6285612620897) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (12649079/16777216:ℚ) (6391266530846,6391266530869) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (8454775/16777216:ℚ) (3375101841211,3375101841238) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (16843383/16777216:ℚ) (10062580775333,10062580775336) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw368,pw3,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw524.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw524 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_leaf box_11011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt131 pt129 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 false check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def pw525 := cornerPower qLo qHi (13681127/16777216:ℚ) (7237281384180,7237281384199) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (11484697/16777216:ℚ) (5484216751243,5484216751268) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (19873305/16777216:ℚ) (13078993136832,13078993136859) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw525,pw526,pw526,pw527]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt132 pt128 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw528 := cornerPower qLo qHi (22881271/33554432:ℚ) (5450905919488,5450905919514) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (35838985/33554432:ℚ) (11100412963224,11100412963235) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (6478857/33554432:ℚ) (737799167482,737799167498) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (14867465/33554432:ℚ) (2752296412706,2752296412732) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw30,pw368,![pw528,pw529,pw530,pw531]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt95 pt118 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw532 := cornerPower qLo qHi (42092851/67108864:ℚ) (4774541769916,4774541769943) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (66959053/67108864:ℚ) (9964641073920,9964641073923) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (8238797/67108864:ℚ) (359941700287,359941700299) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (33404621/67108864:ℚ) (3309776131399,3309776131427) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw30,pw511,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (44421615/67108864:ℚ) (5199931623486,5199931623511) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (64630289/67108864:ℚ) (9420971863917,9420971863924) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (14298641/67108864:ℚ) (862424840821,862424840839) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (39464465/67108864:ℚ) (4310715719520,4310715719547) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw13,pw511,![pw536,pw537,pw538,pw539]⟩

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_leaf box_11100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt135 pt120 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw540 := cornerPower qLo qHi (24045653/33554432:ℚ) (5897050144377,5897050144401) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (34674603/33554432:ℚ) (10534261874116,10534261874122) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (9508779/33554432:ℚ) (1355297671275,1355297671296) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (17897387/33554432:ℚ) (3692905715333,3692905715361) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw13,pw368,![pw540,pw541,pw542,pw543]⟩

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_leaf box_11100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt134 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw544 := cornerPower qLo qHi (13275481/16777216:ℚ) (6900132784502,6900132784522) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (20278951/16777216:ℚ) (13504638798698,13504638798728) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (5598887/16777216:ℚ) (1756216431109,1756216431132) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw544,pw545,pw546,pw546]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt96 pt134 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw547 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (49432233/67108864:ℚ) (6159778148698,6159778148721) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (76396887/67108864:ℚ) (12280800958279,12280800958299) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (17676631/67108864:ℚ) (1206990373575,1206990373595) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (26065239/67108864:ℚ) (2233711566119,2233711566145) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw30,pw547,![pw548,pw549,pw550,pw551]⟩

private def pw552 := cornerPower qLo qHi (51760997/67108864:ℚ) (6626012959771,6626012959792) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (74068123/67108864:ℚ) (11692784463123,11692784463139) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (23736475/67108864:ℚ) (1925774891016,1925774891041) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (32125083/67108864:ℚ) (3111100392332,3111100392359) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw13,pw547,![pw552,pw553,pw554,pw555]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw384.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw384 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11100110 : CornerCheck form profiles criticalQ box_11100110 :=
  cornerCheck_leaf box_11100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt139 pt137 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw556 := cornerPower qLo qHi (1732209/2097152:ℚ) (7385861656312,7385861656330) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (2462095/2097152:ℚ) (12895319277004,12895319277029) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (889231/2097152:ℚ) (2566957624599,2566957624626) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw556,pw557,pw558,pw558]⟩

private def pw559 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw559.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw559 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11100111 : CornerCheck form profiles criticalQ box_11100111 :=
  cornerCheck_leaf box_11100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt138 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def pw560 := cornerPower qLo qHi (20958153/33554432:ℚ) (4742841396758,4742841396785) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (29373495/33554432:ℚ) (8098381899751,8098381899765) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (6304823/33554432:ℚ) (706635080253,706635080268) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (23082039/33554432:ℚ) (5526905955029,5526905955054) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw341,pw3,![pw560,pw561,pw562,pw563]⟩

private def pw564 := cornerPower qLo qHi (45585997/67108864:ℚ) (5417613727904,5417613727929) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (63465907/67108864:ℚ) (9153379441938,9153379441946) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (17328563/67108864:ℚ) (1169538626952,1169538626972) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (42494387/67108864:ℚ) (4846931218392,4846931218419) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw341,pw511,![pw564,pw565,pw566,pw567]⟩

private theorem check_111010000 : CornerCheck form profiles criticalQ box_111010000 :=
  cornerCheck_leaf box_111010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt136 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw568 := cornerPower qLo qHi (46750379/67108864:ℚ) (5638572987265,5638572987290) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (62301525/67108864:ℚ) (8888643594906,8888643594916) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (20358485/67108864:ℚ) (1509853648991,1509853649013) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (45524309/67108864:ℚ) (5405998591768,5405998591793) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw332,pw511,![pw568,pw569,pw570,pw571]⟩

private theorem check_111010001 : CornerCheck form profiles criticalQ box_111010001 :=
  cornerCheck_leaf box_111010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt143 pt123 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw572 := cornerPower qLo qHi (6156961/8388608:ℚ) (6124946411367,6124946411390) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (8523103/8388608:ℚ) (10255306907892,10255306907897) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (2755935/8388608:ℚ) (1713152222325,1713152222349) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (4853087/8388608:ℚ) (4200481462479,4200481462507) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw341,pw368,![pw572,pw573,pw574,pw575]⟩

private theorem check_111010010 : CornerCheck form profiles criticalQ box_111010010 :=
  cornerCheck_leaf box_111010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt137 pt143 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw576 := cornerPower qLo qHi (25210035/33554432:ℚ) (6356016184751,6356016184773) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (33510221/33554432:ℚ) (9979124734337,9979124734340) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (12538701/33554432:ℚ) (2101032345542,2101032345568) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (20927309/33554432:ℚ) (4731783099400,4731783099427) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw332,pw368,![pw576,pw577,pw578,pw579]⟩

private theorem check_111010011 : CornerCheck form profiles criticalQ box_111010011 :=
  cornerCheck_leaf box_111010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt145 pt144 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half false false

private def pw580 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (22122535/33554432:ℚ) (5167214711701,5167214711727) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (28209113/33554432:ℚ) (7595502222728,7595502222745) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (9334745/33554432:ℚ) (1316193237885,1316193237906) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (26111961/33554432:ℚ) (6720182928338,6720182928359) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw580,pw3,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (47914761/67108864:ℚ) (5862775270200,5862775270224) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (61137143/67108864:ℚ) (8626786362628,8626786362640) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (23388407/67108864:ℚ) (1881209069274,1881209069298) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (48554231/67108864:ℚ) (5987273143256,5987273143280) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw580,pw511,![pw585,pw586,pw587,pw588]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw359.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw359 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010100 : CornerCheck form profiles criticalQ box_111010100 :=
  cornerCheck_leaf box_111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt144 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111010101 : RayRectangle := box_11101010.half false true

private def pw589 := cornerPower qLo qHi (49079143/67108864:ℚ) (6090187627791,6090187627814) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (59972761/67108864:ℚ) (8367830375705,8367830375718) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (26418329/67108864:ℚ) (2281860192077,2281860192103) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (51584153/67108864:ℚ) (6590168291440,6590168291461) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw3,pw511,![pw589,pw590,pw591,pw592]⟩

private def pw593 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw593.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw593 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010101 : CornerCheck form profiles criticalQ box_111010101 :=
  cornerCheck_leaf box_111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt148 pt124 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_split box_11101010 false check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def box_111010110 : RayRectangle := box_11101011.half false false

private def pw594 := cornerPower qLo qHi (12896113/16777216:ℚ) (6590228835440,6590228835462) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (16464015/16777216:ℚ) (9705735247861,9705735247866) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (7026831/16777216:ℚ) (2517369460811,2517369460838) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (11221135/16777216:ℚ) (5286081118204,5286081118230) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw580,pw368,![pw594,pw595,pw596,pw597]⟩

private theorem check_111010110 : CornerCheck form profiles criticalQ box_111010110 :=
  cornerCheck_leaf box_111010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt146 pt148 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111010111 : RayRectangle := box_11101011.half false true

private def box_1110101110 : RayRectangle := box_111010111.half true false

private def pw598 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (99499213/134217728:ℚ) (6222577989608,6222577989631) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (126993203/134217728:ℚ) (9160396934393,9160396934401) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (51495731/134217728:ℚ) (2190757626685,2190757626711) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (93438771/134217728:ℚ) (5632649336344,5632649336368) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw580,pw598,![pw599,pw600,pw601,pw602]⟩

private def pw603 := cornerPower qLo qHi (101827977/134217728:ℚ) (6454984620476,6454984620498) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (124664439/134217728:ℚ) (8895585504329,8895585504339) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (57555575/134217728:ℚ) (2613206015062,2613206015088) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (99498615/134217728:ℚ) (6222518714806,6222518714829) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw3,pw598,![pw603,pw604,pw605,pw606]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw524.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw524 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110101110 : CornerCheck form profiles criticalQ box_1110101110 :=
  cornerCheck_leaf box_1110101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt151 pt149 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1110101111 : RayRectangle := box_111010111.half true true

private def pw607 := cornerPower qLo qHi (26374417/33554432:ℚ) (6827554719434,6827554719454) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (32345839/33554432:ℚ) (9435158838131,9435158838138) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (15568623/33554432:ℚ) (2960843810629,2960843810656) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (23957231/33554432:ℚ) (5862717284179,5862717284203) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw3,pw368,![pw607,pw608,pw609,pw610]⟩

private def pw611 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw611.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw611 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110101111 : CornerCheck form profiles criticalQ box_1110101111 :=
  cornerCheck_leaf box_1110101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt150 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111010111 : CornerCheck form profiles criticalQ box_111010111 :=
  cornerCheck_split box_111010111 true check_1110101110 check_1110101111

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_split box_11101011 false check_111010110 check_111010111

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def box_11101100 : RayRectangle := box_1110110.half true false

private def pw612 := cornerPower qLo qHi (54089761/67108864:ℚ) (7104683980519,7104683980539) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (71739359/67108864:ℚ) (11115484993310,11115484993321) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (29796319/67108864:ℚ) (2761307971581,2761307971608) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (38184927/67108864:ℚ) (4091304709684,4091304709712) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw332,pw547,![pw612,pw613,pw614,pw615]⟩

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_leaf box_11101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt140 pt146 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11101101 : RayRectangle := box_1110110.half true true

private def box_111011010 : RayRectangle := box_11101101.half false false

private def pw616 := cornerPower qLo qHi (52925379/67108864:ℚ) (6863808346911,6863808346931) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (72903741/67108864:ℚ) (11402786309514,11402786309527) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (26766397/67108864:ℚ) (2329693905275,2329693905300) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (35155005/67108864:ℚ) (3588839722749,3588839722777) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw341,pw547,![pw616,pw617,pw618,pw619]⟩

private def pw620 := cornerPower qLo qHi (28297535/33554432:ℚ) (7633271979782,7633271979799) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (38811329/33554432:ℚ) (12594568615448,12594568615470) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (15742657/33554432:ℚ) (3013473865297,3013473865324) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw341,pw0,![pw620,pw621,pw622,pw622]⟩

private theorem check_111011010 : CornerCheck form profiles criticalQ box_111011010 :=
  cornerCheck_leaf box_111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt141 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_111011011 : RayRectangle := box_11101101.half false true

private def pw623 := cornerPower qLo qHi (14439863/16777216:ℚ) (7883678018404,7883678018420) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (19114569/16777216:ℚ) (12296445492123,12296445492143) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (8628809/16777216:ℚ) (3485875726571,3485875726599) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw332,pw0,![pw623,pw624,pw625,pw625]⟩

private theorem check_111011011 : CornerCheck form profiles criticalQ box_111011011 :=
  cornerCheck_leaf box_111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt156 pt154 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_split box_11101101 false check_111011010 check_111011011

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 true check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half false true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def box_111011100 : RayRectangle := box_11101110.half false false

private def pw626 := cornerPower qLo qHi (55254143/67108864:ℚ) (7348612161939,7348612161958) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (70574977/67108864:ℚ) (10830898596980,10830898596988) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (32826241/67108864:ℚ) (3219408252075,3219408252102) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (41214849/67108864:ℚ) (4617660010070,4617660010097) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw580,pw547,![pw626,pw627,pw628,pw629]⟩

private theorem check_111011100 : CornerCheck form profiles criticalQ box_111011100 :=
  cornerCheck_leaf box_111011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt154 pt150 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111011101 : RayRectangle := box_11101110.half false true

private def box_1110111010 : RayRectangle := box_111011101.half true false

private def pw630 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (106838595/134217728:ℚ) (6965610683048,6965610683068) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (136431037/134217728:ℚ) (10262624996557,10262624996562) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (60933565/134217728:ℚ) (2860433711808,2860433711836) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (86099389/134217728:ℚ) (4947703615169,4947703615195) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw580,pw630,![pw631,pw632,pw633,pw634]⟩

private def pw635 := cornerPower qLo qHi (109167359/134217728:ℚ) (7207784508629,7207784508648) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (134102273/134217728:ℚ) (9986369475697,9986369475700) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (66993409/134217728:ℚ) (3324248604764,3324248604791) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (92159233/134217728:ℚ) (5510887406229,5510887406254) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw3,pw630,![pw635,pw636,pw637,pw638]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw384.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw384 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111010 : CornerCheck form profiles criticalQ box_1110111010 :=
  cornerCheck_leaf box_1110111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt159 pt153 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1110111011 : RayRectangle := box_111011101.half true true

private def pw639 := cornerPower qLo qHi (56418525/67108864:ℚ) (7595566023792,7595566023809) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (69410595/67108864:ℚ) (10549045623177,10549045623184) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (35856163/67108864:ℚ) (3702949002649,3702949002677) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (44244771/67108864:ℚ) (5167159366376,5167159366402) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw3,pw547,![pw639,pw640,pw641,pw642]⟩

private def pw643 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw643.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw643 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111011 : CornerCheck form profiles criticalQ box_1110111011 :=
  cornerCheck_leaf box_1110111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt158 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111011101 : CornerCheck form profiles criticalQ box_111011101 :=
  cornerCheck_split box_111011101 true check_1110111010 check_1110111011

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_split box_11101110 false check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def box_1110111100 : RayRectangle := box_111011110.half true false

private def pw644 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (111849213/134217728:ℚ) (7490442988770,7490442988787) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (148197635/134217728:ℚ) (11700465481307,11700465481323) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (64311555/134217728:ℚ) (3115813101676,3115813101703) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (72700163/134217728:ℚ) (3784120045011,3784120045039) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw332,pw644,![pw645,pw646,pw647,pw648]⟩

private def pw649 := cornerPower qLo qHi (114177977/134217728:ℚ) (7739127189389,7739127189406) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (145868871/134217728:ℚ) (11410396476737,11410396476750) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (70371399/134217728:ℚ) (3593807445304,3593807445331) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (78760007/134217728:ℚ) (4296102398464,4296102398491) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw580,pw644,![pw649,pw650,pw651,pw652]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw559.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw559 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111100 : CornerCheck form profiles criticalQ box_1110111100 :=
  cornerCheck_leaf box_1110111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt162 pt158 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1110111101 : RayRectangle := box_111011110.half true true

private def pw653 := cornerPower qLo qHi (29461917/33554432:ℚ) (8137054555771,8137054555785) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (37646947/33554432:ℚ) (12000966442158,12000966442175) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (18772579/33554432:ℚ) (3983192779504,3983192779532) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw580,pw0,![pw653,pw654,pw655,pw655]⟩

private def pw656 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw656.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw656 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111101 : CornerCheck form profiles criticalQ box_1110111101 :=
  cornerCheck_leaf box_1110111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt157 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111011110 : CornerCheck form profiles criticalQ box_111011110 :=
  cornerCheck_split box_111011110 true check_1110111100 check_1110111101

private def box_111011111 : RayRectangle := box_11101111.half false true

private def box_1110111110 : RayRectangle := box_111011111.half true false

private def pw657 := cornerPower qLo qHi (116506741/134217728:ℚ) (7990796319759,7990796319774) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (143540107/134217728:ℚ) (11123023838431,11123023838442) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (76431243/134217728:ℚ) (4096518475239,4096518475267) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (84819851/134217728:ℚ) (4831671010264,4831671010291) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw3,pw644,![pw657,pw658,pw659,pw660]⟩

private theorem check_1110111110 : CornerCheck form profiles criticalQ box_1110111110 :=
  cornerCheck_leaf box_1110111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt163 pt161 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1110111111 : RayRectangle := box_111011111.half true true

private def pw661 := cornerPower qLo qHi (7511027/8388608:ℚ) (8393377084830,8393377084843) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (9266189/8388608:ℚ) (11708148360930,11708148360945) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (5071885/8388608:ℚ) (4504568524823,4504568524850) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw661,pw662,pw663,pw663]⟩

private theorem check_1110111111 : CornerCheck form profiles criticalQ box_1110111111 :=
  cornerCheck_leaf box_1110111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111011111 : CornerCheck form profiles criticalQ box_111011111 :=
  cornerCheck_split box_111011111 true check_1110111110 check_1110111111

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_split box_11101111 false check_111011110 check_111011111

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def box_111100000 : RayRectangle := box_11110000.half true false

private def pw664 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (94488595/134217728:ℚ) (5733283096554,5733283096578) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (115226605/134217728:ℚ) (7852084317648,7852084317664) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (48117741/134217728:ℚ) (1967396214816,1967396214841) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (106837997/134217728:ℚ) (6965548888452,6965548888472) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw3,pw664,![pw665,pw666,pw667,pw668]⟩

private def pw669 := cornerPower qLo qHi (99146123/134217728:ℚ) (6187615375765,6187615375788) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (110569077/134217728:ℚ) (7355020399868,7355020399886) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (60237429/134217728:ℚ) (2808811992012,2808811992039) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (118957685/134217728:ℚ) (8258866002677,8258866002691) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw511,pw664,![pw669,pw670,pw671,pw672]⟩

private def gap50Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_leaf box_111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt167 pt131 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half true true

private def pw673 := cornerPower qLo qHi (51407907/67108864:ℚ) (6554516279453,6554516279475) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (57643997/67108864:ℚ) (7858715781434,7858715781450) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (32478173/67108864:ℚ) (3165471220967,3165471220995) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw511,pw511,![pw673,pw674,pw675,pw674]⟩

private def pw676 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap51Cap : ℚ := cornerSeparatedError qHi (9/16:ℚ) (5/8:ℚ) pw676.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw676 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_leaf box_111100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt149 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 true check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw677 := cornerPower qLo qHi (53736671/67108864:ℚ) (7031316538073,7031316538093) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (55315233/67108864:ℚ) (7361493767339,7361493767357) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (38538017/67108864:ℚ) (4151428417152,4151428417179) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (63703841/67108864:ℚ) (9207828726123,9207828726131) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw368,pw511,![pw677,pw678,pw679,pw680]⟩

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_leaf box_11110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt169 pt132 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half false false

private def box_1111001000 : RayRectangle := box_111100100.half true false

private def pw681 := cornerPower qLo qHi (50243525/67108864:ℚ) (6320778225319,6320778225341) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (58808379/67108864:ℚ) (8111798883077,8111798883091) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (29448251/67108864:ℚ) (2710357696277,2710357696304) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (54614075/67108864:ℚ) (7214147158015,7214147158033) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw664,pw511,![pw681,pw682,pw683,pw684]⟩

private def pw685 := cornerPower qLo qHi (104156741/134217728:ℚ) (6690521436833,6690521436854) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (122335675/134217728:ℚ) (8633652100559,8633652100571) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (63615419/134217728:ℚ) (3062526715572,3062526715600) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (105558459/134217728:ℚ) (6833791404173,6833791404194) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw664,pw598,![pw685,pw686,pw687,pw688]⟩

private theorem check_1111001000 : CornerCheck form profiles criticalQ box_1111001000 :=
  cornerCheck_leaf box_1111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt152 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111001001 : RayRectangle := box_111100100.half true true

private def pw689 := cornerPower qLo qHi (421197/524288:ℚ) (7067965124939,7067965124958) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (496307/524288:ℚ) (9167416411486,9167416411495) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (266931/524288:ℚ) (3430323753257,3430323753285) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (398003/524288:ℚ) (6461093508922,6461093508944) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw664,pw368,![pw689,pw690,pw691,pw692]⟩

private theorem check_1111001001 : CornerCheck form profiles criticalQ box_1111001001 :=
  cornerCheck_leaf box_1111001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt153 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111100100 : CornerCheck form profiles criticalQ box_111100100 :=
  cornerCheck_split box_111100100 true check_1111001000 check_1111001001

private def box_111100101 : RayRectangle := box_11110010.half false true

private def box_1111001010 : RayRectangle := box_111100101.half true false

private def pw693 := cornerPower qLo qHi (106485505/134217728:ℚ) (6929159196332,6929159196352) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (120006911/134217728:ℚ) (8374619337763,8374619337776) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (69675263/134217728:ℚ) (3537623581755,3537623581782) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (111618303/134217728:ℚ) (7465948187916,7465948187934) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw511,pw598,![pw693,pw694,pw695,pw696]⟩

private theorem check_1111001010 : CornerCheck form profiles criticalQ box_1111001010 :=
  cornerCheck_leaf box_1111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt172 pt169 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111001011 : RayRectangle := box_111100101.half true true

private def pw697 := cornerPower qLo qHi (27538799/33554432:ℚ) (7311432223425,7311432223443) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (31181457/33554432:ℚ) (8902529413694,8902529413704) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (18598545/33554432:ℚ) (3924824112586,3924824112614) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (26987153/33554432:ℚ) (7080663032503,7080663032523) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw511,pw368,![pw697,pw698,pw699,pw700]⟩

private theorem check_1111001011 : CornerCheck form profiles criticalQ box_1111001011 :=
  cornerCheck_leaf box_1111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt173 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111100101 : CornerCheck form profiles criticalQ box_111100101 :=
  cornerCheck_split box_111100101 true check_1111001010 check_1111001011

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_split box_11110010 false check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def pw701 := cornerPower qLo qHi (111143033/134217728:ℚ) (7415625082914,7415625082931) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (115349383/134217728:ℚ) (7865349311131,7865349311147) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (81794951/134217728:ℚ) (4561428777048,4561428777075) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (123737991/134217728:ℚ) (8791035028715,8791035028726) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw368,pw598,![pw701,pw702,pw703,pw704]⟩

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_leaf box_111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt174 pt170 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half true true

private def pw705 := cornerPower qLo qHi (28703181/33554432:ℚ) (7807429332399,7807429332415) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (30017075/33554432:ℚ) (8381410331621,8381410331634) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (21628467/33554432:ℚ) (4985507443033,4985507443059) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw368,pw368,![pw705,pw706,pw707,pw706]⟩

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_leaf box_111100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt175 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 true check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw708 := cornerPower qLo qHi (58394199/67108864:ℚ) (8021436083820,8021436083835) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (50657705/67108864:ℚ) (6403561619038,6403561619060) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (75823529/67108864:ℚ) (12135040223379,12135040223398) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw511,![pw708,pw709,pw709,pw710]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt170 pt133 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def pw711 := cornerPower qLo qHi (56065435/67108864:ℚ) (7520361070851,7520361070868) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (52986469/67108864:ℚ) (6876369712591,6876369712611) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (44597861/67108864:ℚ) (5232669081523,5232669081549) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (69763685/67108864:ℚ) (10634225506754,10634225506762) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw547,pw511,![pw711,pw712,pw713,pw714]⟩

private def pw715 := cornerPower qLo qHi (29867563/33554432:ℚ) (8315339436902,8315339436916) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (28852693/33554432:ℚ) (7871984906283,7871984906298) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (24658389/33554432:ℚ) (6136991014832,6136991014855) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (33046997/33554432:ℚ) (9761372625050,9761372625054) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw547,pw368,![pw715,pw716,pw717,pw718]⟩

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_leaf box_11110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt177 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11110111 : RayRectangle := box_1111011.half false true

private def pw719 := cornerPower qLo qHi (31031945/33554432:ℚ) (8834967466167,8834967466177) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (27688311/33554432:ℚ) (7374446806517,7374446806535) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (36076919/33554432:ℚ) (11217443890159,11217443890170) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw0,pw368,![pw719,pw720,pw720,pw721]⟩

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_leaf box_11110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt180 pt178 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def box_111110000 : RayRectangle := box_11111000.half false false

private def box_1111100000 : RayRectangle := box_111110000.half true false

private def pw722 := cornerPower qLo qHi (111496123/134217728:ℚ) (7452999386130,7452999386148) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (131773509/134217728:ℚ) (9712906111210,9712906111215) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (73053253/134217728:ℚ) (3813290956808,3813290956836) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (98219077/134217728:ℚ) (6096166794176,6096166794199) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw664,pw630,![pw722,pw723,pw724,pw725]⟩

private theorem check_1111100000 : CornerCheck form profiles criticalQ box_1111100000 :=
  cornerCheck_leaf box_1111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt160 pt173 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111100001 : RayRectangle := box_111110000.half true true

private def pw726 := cornerPower qLo qHi (57582907/67108864:ℚ) (7845519488275,7845519488291) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (68246213/67108864:ℚ) (10269945011683,10269945011688) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (38886085/67108864:ℚ) (4211013231252,4211013231279) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (47274693/67108864:ℚ) (5739130512425,5739130512449) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw664,pw547,![pw726,pw727,pw728,pw729]⟩

private theorem check_1111100001 : CornerCheck form profiles criticalQ box_1111100001 :=
  cornerCheck_leaf box_1111100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt161 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111110000 : CornerCheck form profiles criticalQ box_111110000 :=
  cornerCheck_split box_111110000 true check_1111100000 check_1111100001

private def box_111110001 : RayRectangle := box_11111000.half false true

private def box_1111100010 : RayRectangle := box_111110001.half true false

private def pw730 := cornerPower qLo qHi (113824887/134217728:ℚ) (7701228788021,7701228788038) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (129444745/134217728:ℚ) (9442255279441,9442255279447) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (79113097/134217728:ℚ) (4326668638613,4326668638641) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (104278921/134217728:ℚ) (6702964882320,6702964882341) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw511,pw630,![pw730,pw731,pw732,pw733]⟩

private theorem check_1111100010 : CornerCheck form profiles criticalQ box_1111100010 :=
  cornerCheck_leaf box_1111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt182 pt175 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111100011 : RayRectangle := box_111110001.half true true

private def pw734 := cornerPower qLo qHi (58747289/67108864:ℚ) (8098447228367,8098447228382) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (67081831/67108864:ℚ) (9993616157332,9993616157335) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (41916007/67108864:ℚ) (4742787774528,4742787774554) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (50304615/67108864:ℚ) (6332963461721,6332963461743) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw511,pw547,![pw734,pw735,pw736,pw737]⟩

private theorem check_1111100011 : CornerCheck form profiles criticalQ box_1111100011 :=
  cornerCheck_leaf box_1111100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt183 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111110001 : CornerCheck form profiles criticalQ box_111110001 :=
  cornerCheck_split box_111110001 true check_1111100010 check_1111100011

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_split box_11111000 false check_111110000 check_111110001

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half false false

private def pw738 := cornerPower qLo qHi (14060495/16777216:ℚ) (7557929024229,7557929024247) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (15299633/16777216:ℚ) (8640519854146,8640519854157) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (10056753/16777216:ℚ) (4443476491111,4443476491138) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (14251057/16777216:ℚ) (7720923330282,7720923330299) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw598,pw368,![pw738,pw739,pw740,pw741]⟩

private def pw742 := cornerPower qLo qHi (59911671/67108864:ℚ) (8354324631667,8354324631680) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (65917449/67108864:ℚ) (9720078928995,9720078928999) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (44945929/67108864:ℚ) (5297544697994,5297544698019) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (53334537/67108864:ℚ) (6948101257906,6948101257926) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw598,pw547,![pw742,pw743,pw744,pw745]⟩

private theorem check_111110010 : CornerCheck form profiles criticalQ box_111110010 :=
  cornerCheck_leaf box_111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt185 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111110011 : RayRectangle := box_11111001.half false true

private def pw746 := cornerPower qLo qHi (61076053/67108864:ℚ) (8613127766650,8613127766662) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (64753067/67108864:ℚ) (9449353689702,9449353689709) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (47975851/67108864:ℚ) (5874627087002,5874627087026) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (56364459/67108864:ℚ) (7584032556527,7584032556544) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw368,pw547,![pw746,pw747,pw748,pw749]⟩

private theorem check_111110011 : CornerCheck form profiles criticalQ box_111110011 :=
  cornerCheck_leaf box_111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt187 pt177 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_split box_11111001 false check_111110010 check_111110011

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def box_1111101000 : RayRectangle := box_111110100.half false false

private def pw750 := cornerPower qLo qHi (118835505/134217728:ℚ) (8245425468599,8245425468613) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (141211343/134217728:ℚ) (10838365638005,10838365638014) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (82491087/134217728:ℚ) (4623111840945,4623111840972) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (90879695/134217728:ℚ) (5390110396953,5390110396979) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw664,pw644,![pw750,pw751,pw752,pw753]⟩

private theorem check_1111101000 : CornerCheck form profiles criticalQ box_1111101000 :=
  cornerCheck_leaf box_1111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt165 pt183 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1111101001 : RayRectangle := box_111110100.half false true

private def pw754 := cornerPower qLo qHi (121164269/134217728:ℚ) (8502990419540,8502990419552) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (138882579/134217728:ℚ) (10556440366820,10556440366827) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (88550931/134217728:ℚ) (5172842103458,5172842103484) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (96939539/134217728:ℚ) (5970774102204,5970774102228) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw511,pw644,![pw754,pw755,pw756,pw757]⟩

private theorem check_1111101001 : CornerCheck form profiles criticalQ box_1111101001 :=
  cornerCheck_leaf box_1111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt183 pt189 pt185 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_split box_111110100 false check_1111101000 check_1111101001

private def box_111110101 : RayRectangle := box_11111010.half true true

private def box_1111101010 : RayRectangle := box_111110101.half false false

private def pw758 := cornerPower qLo qHi (30626299/33554432:ℚ) (8652621774489,8652621774500) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (36482565/33554432:ℚ) (11418008517675,11418008517688) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (21802501/33554432:ℚ) (5049239287162,5049239287188) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw664,pw0,![pw758,pw759,pw760,pw760]⟩

private theorem check_1111101010 : CornerCheck form profiles criticalQ box_1111101010 :=
  cornerCheck_leaf box_1111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt166 pt189 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111101011 : RayRectangle := box_111110101.half false true

private def pw761 := cornerPower qLo qHi (15604245/16777216:ℚ) (8914765438399,8914765438409) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (17950187/16777216:ℚ) (11130564569826,11130564569837) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (11658731/16777216:ℚ) (5616518249913,5616518249938) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw511,pw0,![pw761,pw762,pw763,pw763]⟩

private theorem check_1111101011 : CornerCheck form profiles criticalQ box_1111101011 :=
  cornerCheck_leaf box_1111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt189 pt191 pt190 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_split box_111110101 false check_1111101010 check_1111101011

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw764 := cornerPower qLo qHi (125821797/134217728:ℚ) (9026834144213,9026834144222) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (134225051/134217728:ℚ) (10000864778876,10000864778879) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (100670619/134217728:ℚ) (6339089168439,6339089168462) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (109059227/134217728:ℚ) (7196472066678,7196472066697) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw368,pw644,![pw764,pw765,pw766,pw767]⟩

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_leaf box_111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt190 pt188 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def box_1111101110 : RayRectangle := box_111110111.half false false

private def pw768 := cornerPower qLo qHi (123493033/134217728:ℚ) (8763467618674,8763467618684) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (136553815/134217728:ℚ) (10277266952911,10277266952916) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (94610775/134217728:ℚ) (5745037681438,5745037681463) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (102999383/134217728:ℚ) (6573074047219,6573074047240) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw598,pw644,![pw768,pw769,pw770,pw771]⟩

private def pw772 := cornerPower qLo qHi (31790681/33554432:ℚ) (9179785505744,9179785505752) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (35318183/33554432:ℚ) (10845834578152,10845834578161) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (24832423/33554432:ℚ) (6205783118295,6205783118318) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw598,pw0,![pw772,pw773,pw774,pw774]⟩

private theorem check_1111101110 : CornerCheck form profiles criticalQ box_1111101110 :=
  cornerCheck_leaf box_1111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt192 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111101111 : RayRectangle := box_111110111.half false true

private def pw775 := cornerPower qLo qHi (4046609/4194304:ℚ) (9447659993859,9447659993866) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (4341999/4194304:ℚ) (10563837022738,10563837022745) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (3293423/4194304:ℚ) (6816466410328,6816466410348) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw368,pw0,![pw775,pw776,pw777,pw777]⟩

private theorem check_1111101111 : CornerCheck form profiles criticalQ box_1111101111 :=
  cornerCheck_leaf box_1111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt194 pt195 pt193 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_split box_111110111 false check_1111101110 check_1111101111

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

private def pw778 := cornerPower qLo qHi (118482415/134217728:ℚ) (8206628881110,8206628881123) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (124787217/134217728:ℚ) (8909475322593,8909475322603) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (91232785/134217728:ℚ) (5423340231557,5423340231582) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (116398609/134217728:ℚ) (7979044792545,7979044792561) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw368,pw630,![pw778,pw779,pw780,pw781]⟩

private def pw782 := cornerPower qLo qHi (123139943/134217728:ℚ) (8723787363170,8723787363181) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (120129689/134217728:ℚ) (8388203356845,8388203356858) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (103352473/134217728:ℚ) (6608823823770,6608823823791) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (128518297/134217728:ℚ) (9335369388754,9335369388761) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw547,pw630,![pw782,pw783,pw784,pw785]⟩

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt177 pt197 pt180 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw786 := cornerPower qLo qHi (63404817/67108864:ℚ) (9139418722793,9139418722801) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (62424303/67108864:ℚ) (8916423230618,8916423230628) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (54035695/67108864:ℚ) (7093431560599,7093431560619) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw547,pw547,![pw786,pw787,pw788,pw787]⟩

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_leaf box_111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt197 pt188 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw789 := cornerPower qLo qHi (127797471/134217728:ℚ) (9252517502426,9252517502434) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (115472161/134217728:ℚ) (7878622566432,7878622566448) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (140637985/134217728:ℚ) (10768699339473,10768699339481) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw0,pw630,![pw789,pw790,pw790,pw791]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt198 pt181 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw792 := cornerPower qLo qHi (65733581/67108864:ℚ) (9677141113264,9677141113269) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (60095539/67108864:ℚ) (8394998413007,8394998413020) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (68484147/67108864:ℚ) (10326752746617,10326752746622) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw0,pw547,![pw792,pw793,pw793,pw794]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt198 pt199 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw795 := cornerPower qLo qHi (130479325/134217728:ℚ) (9562146479221,9562146479226) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (129567523/134217728:ℚ) (9456454068528,9456454068534) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (112790307/134217728:ℚ) (7590579574950,7590579574968) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (121178915/134217728:ℚ) (8504619529872,8504619529885) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw547,pw644,![pw795,pw796,pw797,pw798]⟩

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_leaf box_111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt188 pt193 pt199 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw799 := cornerPower qLo qHi (16768627/16777216:ℚ) (9991887089962,9991887089965) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (16785805/16777216:ℚ) (10008115339958,10008115339961) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (14688653/16777216:ℚ) (8100047293956,8100047293970) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw547,pw0,![pw799,pw800,pw801,pw801]⟩

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_leaf box_111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt193 pt196 pt202 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def pw802 := cornerPower qLo qHi (64569199/67108864:ℚ) (9406861811464,9406861811471) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (61259921/67108864:ℚ) (8654261406610,8654261406621) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (57065617/67108864:ℚ) (7734106154878,7734106154895) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (65454225/67108864:ℚ) (9612038818395,9612038818400) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw644,pw547,![pw802,pw803,pw804,pw805]⟩

private def pw806 := cornerPower qLo qHi (132808089/134217728:ℚ) (9834049358686,9834049358690) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (127238759/134217728:ℚ) (9188486746621,9188486746629) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (118850151/134217728:ℚ) (8247036190375,8247036190389) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw644,pw644,![pw806,pw807,pw808,pw807]⟩

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_leaf box_1111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt199 pt202 pt204 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw809 := cornerPower qLo qHi (135136853/134217728:ℚ) (10108755656036,10108755656040) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (124909995/134217728:ℚ) (8923373137360,8923373137370) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (133298603/134217728:ℚ) (9891679131818,9891679131821) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw0,pw644,![pw809,pw810,pw810,pw811]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_leaf box_1111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt204 pt205 pt201 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw812 := cornerPower qLo qHi (34119445/33554432:ℚ) (10268198449887,10268198449892) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (32989419/33554432:ℚ) (9734430426355,9734430426360) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (30892267/33554432:ℚ) (8772021126670,8772021126680) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw644,pw0,![pw812,pw813,pw814,pw814]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt202 pt203 pt205 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def pw815 := cornerPower qLo qHi (8675409/8388608:ℚ) (10547281690412,10547281690419) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (8101807/8388608:ℚ) (9463556415530,9463556415537) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw815,pw816,pw816,pw816]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt205 pt207 pt206 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)], ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)], ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)], ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)], ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)], ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)], ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)], ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)], ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox011Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)], ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)], ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)], ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)], ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)], ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)], ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)], ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)], ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 1 HlawkaCompactBox011Chart1.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox011Chart1.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

