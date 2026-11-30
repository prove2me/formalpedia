-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:29:26.792046+00:00
-- url     : https://prove2.me/submissions/5d120e97-0597-43eb-a9d2-b7586849c6ec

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox100Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(851563/1000000:ℚ), (139961/250000:ℚ), (-411407/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)] ![(23976563/100000000:ℚ), (8358711/25000000:ℚ), (42588593/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)] ![(19976563/100000000:ℚ), (8358711/25000000:ℚ), (46588593/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)] ![(18101563/100000000:ℚ), (9827461/25000000:ℚ), (42588593/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (131/400:ℚ), (61/400:ℚ), (3/100:ℚ)] ![(18101563/100000000:ℚ), (8827461/25000000:ℚ), (46588593/100000000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)] ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)] ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)] ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (131/400:ℚ), (57/400:ℚ), (3/100:ℚ)] ![(69/400:ℚ), (143/400:ℚ), (47/100:ℚ)]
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

private def diagRadius : ℚ := (1/64:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (411407/1000000:ℚ) (2447006214691,2447006214717) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2411407/1000000:ℚ) (40353799793758,40353799794139) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (126297/200000:ℚ) (4825950944674,4825950944701) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (73703/200000:ℚ) (2055169765106,2055169765130) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (326297/200000:ℚ) (21723821135100,21723821135217) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (971251/2000000:ℚ) (3182728656959,3182728656986) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1028749/2000000:ℚ) (3486492409198,3486492409226) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2971251/2000000:ℚ) (18727071374746,18727071374828) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (1411407/2000000:ℚ) (5755353142790,5755353142815) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (588593/2000000:ℚ) (1438945346997,1438945347019) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/155:ℚ) (6927278196184,6927278196252) (by decide +kernel)

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_sharp box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw17 := cornerPower qLo qHi (1191329/2000000:ℚ) (4399326152671,4399326152698) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (191329/2000000:ℚ) (242397562623,242397562632) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (808671/2000000:ℚ) (2380677767276,2380677767302) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (2191329/2000000:ℚ) (11558127824521,11558127824535) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw17,pw18,pw19,pw20]⟩

private def pw21 := cornerPower qLo qHi (139961/250000:ℚ) (3987454008059,3987454008086) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (360039/250000:ℚ) (17826791196683,17826791196755) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw21,pw21,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (669883/1000000:ℚ) (5299255644995,5299255645020) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (169883/1000000:ℚ) (602305036385,602305036400) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1330117/1000000:ℚ) (15716678059918,15716678059969) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw23,pw24,pw25,pw24]⟩

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw31 := cornerPower qLo qHi (506219/800000:ℚ) (4841570426246,4841570426273) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (106219/800000:ℚ) (407535788993,407535789005) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (693781/800000:ℚ) (7978884856296,7978884856311) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (2971251/4000000:ℚ) (6242357124939,6242357124961) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1028749/4000000:ℚ) (1162164136398,1162164136418) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3028749/4000000:ℚ) (6434899200494,6434899200516) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (971251/4000000:ℚ) (1060909552318,1060909552337) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw34,pw35,pw36,pw37]⟩

private def gap3Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_sharp box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw39,pw40,pw41] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half false true

private def pw42 := cornerPower qLo qHi (389961/500000:ℚ) (6743807331746,6743807331767) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (110039/500000:ℚ) (907838533377,907838533394) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (610039/500000:ℚ) (13706327366298,13706327366330) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw42,pw43,pw44,pw43]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt6 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw15] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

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

private def pw48 := cornerPower qLo qHi (185381/250000:ℚ) (6225200318856,6225200318879) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (189619/250000:ℚ) (6452266896827,6452266896849) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (310381/250000:ℚ) (14090141058719,14090141058754) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw48,pw49,pw48,pw50]⟩

private def pw51 := cornerPower qLo qHi (2674377/4000000:ℚ) (5283106145096,5283106145121) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1325623/4000000:ℚ) (1736955325148,1736955325171) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (674377/4000000:ℚ) (595079192966,595079192981) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (4674377/4000000:ℚ) (12801017714629,12801017714653) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (3114533/4000000:ℚ) (6726153797670,6726153797691) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (2885467/4000000:ℚ) (5959128768238,5959128768262) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1114533/4000000:ℚ) (1319465446903,1319465446924) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw55,pw56,pw57,pw55]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (64/105:ℚ) (8142599372157,8142599372203) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw58,pw38,pw59] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def pw60 := cornerPower qLo qHi (578891/800000:ℚ) (5988575969844,5988575969867) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (421109/800000:ℚ) (3616413992745,3616413992773) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (178891/800000:ℚ) (931063975634,931063975652) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (778891/800000:ℚ) (9585027270933,9585027270939) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (760723/1000000:ℚ) (6482589643351,6482589643373) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (489277/1000000:ℚ) (3220742475523,3220742475551) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (239277/1000000:ℚ) (1036528635099,1036528635118) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (510723/1000000:ℚ) (3447345629864,3447345629892) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt3 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw69,pw39,pw70] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw71 := cornerPower qLo qHi (5937347/8000000:ℚ) (6233776543482,6233776543505) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4062653/8000000:ℚ) (3416463834326,3416463834354) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (62653/8000000:ℚ) (4590227549,4590227552) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw71,pw72,pw73,pw71]⟩

private def pw74 := cornerPower qLo qHi (6377503/8000000:ℚ) (6981960322782,6981960322802) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (5622497/8000000:ℚ) (5718023650950,5718023650975) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (377503/8000000:ℚ) (79080780424,79080780429) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (4377503/8000000:ℚ) (3845529234906,3845529234934) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw78.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw78.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw80,pw81,pw82] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw83 := cornerPower qLo qHi (326297/400000:ℚ) (7241273711734,7241273711753) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (273703/400000:ℚ) (5480613697119,5480613697144) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (73703/400000:ℚ) (685056588367,685056588383) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (126297/400000:ℚ) (1608650314890,1608650314913) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw83,pw84,pw85,pw86]⟩

private def gap9Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_sharp box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw88,pw78,pw38] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw89 := cornerPower qLo qHi (851563/1000000:ℚ) (7751686821800,7751686821816) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1148437/1000000:ℚ) (12452817402328,12452817402349) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw89,pw90,pw89,pw89]⟩

private def pw91 := cornerPower qLo qHi (3554689/4000000:ℚ) (8293873138215,8293873138229) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (4445311/4000000:ℚ) (11821105757523,11821105757539) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1554689/4000000:ℚ) (2236172449141,2236172449167) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw91,pw92,pw93,pw93]⟩

private def pw94 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt12 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw95,pw96,pw97] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw98 := cornerPower qLo qHi (1451563/1600000:ℚ) (8570009397217,8570009397229) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (1748437/1600000:ℚ) (11509822182376,11509822182390) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (251563/1600000:ℚ) (532751989317,532751989331) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw98,pw99,pw100,pw100]⟩

private def pw101 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw102,pw103,pw45] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw104 := cornerPower qLo qHi (1851563/2000000:ℚ) (8849469263919,8849469263929) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (2148437/2000000:ℚ) (11201615172347,11201615172358) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (148437/2000000:ℚ) (162107888414,162107888421) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw104,pw105,pw106,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw108,pw109,pw28] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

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

private def pw110 := cornerPower qLo qHi (1158813/1600000:ℚ) (5997030461728,5997030461751) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (441187/1600000:ℚ) (1297829970218,1297829970239) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (841187/1600000:ℚ) (3609399831757,3609399831784) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (758813/1600000:ℚ) (3065459448724,3065459448752) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (6234221/8000000:ℚ) (6734978429963,6734978429983) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (3765779/8000000:ℚ) (3029315772474,3029315772501) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (2234221/8000000:ℚ) (1324305123248,1324305123269) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw114,pw115,pw115,pw116]⟩

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_sharp box_110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt14 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw14,pw69,pw13] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_110001 : RayRectangle := box_11000.half false true

private def pw117 := cornerPower qLo qHi (3191329/4000000:ℚ) (6990907314110,6990907314130) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1808671/4000000:ℚ) (2842253215506,2842253215533) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2808671/4000000:ℚ) (5709716580677,5709716580701) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (191329/4000000:ℚ) (80799187540,80799187546) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_sharp box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt8 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw121,pw58,pw121] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw122 := cornerPower qLo qHi (2464001/3200000:ℚ) (6608339328586,6608339328607) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1535999/3200000:ℚ) (3124488038006,3124488038033) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1135999/3200000:ℚ) (1936993662427,1936993662451) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1264001/3200000:ℚ) (2294151363870,2294151363896) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw68,pw26,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (13200317/16000000:ℚ) (7372235021667,7372235021685) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (10799683/16000000:ℚ) (5363307241048,5363307241074) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (4799683/16000000:ℚ) (1483239681169,1483239681191) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (3200317/16000000:ℚ) (780237715019,780237715035) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw68,pw12,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw130.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw130 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw131 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_sharp box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw131,pw132,pw133] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw134 := cornerPower qLo qHi (6674377/8000000:ℚ) (7504060631559,7504060631577) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (5325623/8000000:ℚ) (5246940175190,5246940175216) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (3325623/8000000:ℚ) (2487627761917,2487627761943) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (674377/8000000:ℚ) (198359730988,198359730996) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw138.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_sharp box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw131,pw121,pw140] (by decide +kernel) (gx:=gap11Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw141 := cornerPower qLo qHi (3411407/4000000:ℚ) (7770288805432,7770288805448) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (2588593/4000000:ℚ) (5017045968714,5017045968740) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (588593/4000000:ℚ) (479648448998,479648449011) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw141,pw142,pw142,pw143]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_sharp box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw27,pw88,pw81] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw144 := cornerPower qLo qHi (1669883/2000000:ℚ) (7513248850751,7513248850768) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (830117/2000000:ℚ) (2481518861332,2481518861359) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2330117/2000000:ℚ) (12739684371535,12739684371558) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw144,pw145,pw146,pw145]⟩

private def pw147 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw148 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt24 pt9 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw147,pw148,pw149] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw150 := cornerPower qLo qHi (889961/1000000:ℚ) (8312944757626,8312944757639) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (610039/1000000:ℚ) (4568775788773,4568775788800) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1110039/1000000:ℚ) (11799385935461,11799385935477) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw150,pw151,pw152,pw151]⟩

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_sharp box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw153,pw70,pw154] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw155 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (435381/500000:ℚ) (8030505998197,8030505998212) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (439619/500000:ℚ) (8154753141727,8154753141741) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (64619/500000:ℚ) (390469246595,390469246607) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (60381/500000:ℚ) (350666232719,350666232730) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw155,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (14080629/16000000:ℚ) (8166535738441,8166535738455) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (13919371/16000000:ℚ) (8018796253429,8018796253444) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3919371/16000000:ℚ) (1075822666368,1075822666387) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (80629/16000000:ℚ) (2282152465,2282152468) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw68,pw155,![pw160,pw161,pw162,pw163]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw165 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt31 pt26 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw94,pw164,pw165] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw166 := cornerPower qLo qHi (7114533/8000000:ℚ) (8303406927053,8303406927066) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (6885467/8000000:ℚ) (7883684845893,7883684845909) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2885467/8000000:ℚ) (1986376256078,1986376256102) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (885467/8000000:ℚ) (305426306055,305426306065) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw26,pw155,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt32 pt27 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw40,pw149,pw170] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def pw171 := cornerPower qLo qHi (7554689/8000000:ℚ) (9132224925302,9132224925311) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (8445311/8000000:ℚ) (10896506673844,10896506673854) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2445311/8000000:ℚ) (1528027690440,1528027690463) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw171,pw172,pw173,pw173]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw38.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw175 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw176 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt21 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw175,pw176,pw164] (by decide +kernel) (gx:=gap6Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw177 := cornerPower qLo qHi (726297/800000:ℚ) (8579659085126,8579659085138) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (673703/800000:ℚ) (7616013613726,7616013613743) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (473703/800000:ℚ) (4358009062969,4358009062996) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (273703/800000:ℚ) (1826871232371,1826871232395) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw12,pw155,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt33 pt28 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw40,pw153,pw181] (by decide +kernel) (gx:=gap8Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw182 := cornerPower qLo qHi (3851563/4000000:ℚ) (9418249346268,9418249346275) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (4148437/4000000:ℚ) (10594519176402,10594519176409) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (2148437/4000000:ℚ) (3733871724116,3733871724144) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw182,pw183,pw184,pw184]⟩

private def pw185 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw186 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw187 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw188 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw185,pw186,pw187,pw188] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw189 := cornerPower qLo qHi (1889961/2000000:ℚ) (9142103500914,9142103500922) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1610039/2000000:ℚ) (7090986798778,7090986798797) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (2110039/2000000:ℚ) (10885966646074,10885966646084) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw155,![pw189,pw190,pw191,pw190]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt35 pt30 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw139,pw102,pw79] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw192 := cornerPower qLo qHi (7411407/8000000:ℚ) (8859233871534,8859233871544) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (6588593/8000000:ℚ) (7351770315336,7351770315354) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (4588593/8000000:ℚ) (4143558659831,4143558659859) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw155,pw155,![pw192,pw193,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (7851563/8000000:ℚ) (9707516233217,9707516233221) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8148437/8000000:ℚ) (10295675736028,10295675736033) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (6148437/8000000:ℚ) (6588685089437,6588685089458) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw155,pw0,![pw195,pw196,pw197,pw197]⟩

private def pw198 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_sharp box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw198,pw87,pw45] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw199 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1526297/1600000:ℚ) (9279797315935,9279797315943) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1473703/1600000:ℚ) (8778108918404,8778108918414) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1273703/1600000:ℚ) (6966370913069,6966370913088) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1073703/1600000:ℚ) (5314075589651,5314075589676) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw155,pw199,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (3889961/4000000:ℚ) (9567502510235,9567502510241) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3610039/4000000:ℚ) (8499491341077,8499491341090) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4110039/4000000:ℚ) (10439514246065,10439514246071) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw199,![pw204,pw205,pw206,pw205]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw38.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw207 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_sharp box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt37 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw101,pw186,pw207] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def pw208 := cornerPower qLo qHi (15411407/16000000:ℚ) (9423244666636,9423244666643) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (14588593/16000000:ℚ) (8638385548806,8638385548817) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (12588593/16000000:ℚ) (6838133624632,6838133624652) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw199,pw199,![pw208,pw209,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (15851563/16000000:ℚ) (9853357579014,9853357579018) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16148437/16000000:ℚ) (10147440403209,10147440403213) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (14148437/16000000:ℚ) (8228956146722,8228956146736) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw199,pw0,![pw211,pw212,pw213,pw213]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw40.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw214 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw215,pw101,pw94] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw216 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3126297/3200000:ℚ) (9637415528948,9637415528953) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (3073703/3200000:ℚ) (9381711058214,9381711058221) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (2873703/3200000:ℚ) (8432753738846,8432753738858) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (2673703/3200000:ℚ) (7521675178423,7521675178441) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw199,pw216,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (7889961/8000000:ℚ) (9782869128437,9782869128442) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (7610039/8000000:ℚ) (9238498511145,9238498511153) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (8110039/8000000:ℚ) (10218885011895,10218885011900) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw216,![pw221,pw222,pw223,pw222]⟩

private def pw224 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw40.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw185,pw215,pw174] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw225 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (3935381/4000000:ℚ) (9745165800779,9745165800784) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (3939619/4000000:ℚ) (9761804491172,9761804491176) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3564619/4000000:ℚ) (8330624934794,8330624934808) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (3439619/4000000:ℚ) (7872383810529,7872383810545) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw199,pw225,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (15889961/16000000:ℚ) (9891214669257,9891214669261) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (15610039/16000000:ℚ) (9616467107670,9616467107675) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (16110039/16000000:ℚ) (10109223862778,10109223862781) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw225,![pw230,pw231,pw232,pw231]⟩

private def pw233 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw107.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw234 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw214,pw234,pw82] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw235 := cornerPower qLo qHi (6326297/6400000:ℚ) (9818090006877,9818090006882) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (6273703/6400000:ℚ) (9689035223399,9689035223404) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (6073703/6400000:ℚ) (9204060663466,9204060663474) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (5873703/6400000:ℚ) (8728339526884,8728339526895) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw216,pw225,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (31851563/32000000:ℚ) (9926578849374,9926578849377) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (32148437/32000000:ℚ) (10073620645549,10073620645553) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (30148437/32000000:ℚ) (9098566335457,9098566335466) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw216,pw0,![pw239,pw240,pw241,pw241]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw185.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt43 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw234,pw174,pw174] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw242 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (7935381/8000000:ℚ) (9872279426891,9872279426895) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (7939619/8000000:ℚ) (9880637331842,9880637331846) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (7564619/8000000:ℚ) (9151257395020,9151257395029) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (7439619/8000000:ℚ) (8912743430100,8912743430110) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw216,pw242,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (31889961/32000000:ℚ) (9945552439793,9945552439797) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (31610039/32000000:ℚ) (9807541607036,9807541607040) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (32110039/32000000:ℚ) (10054557193023,10054557193026) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw242,![pw247,pw248,pw249,pw248]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw107.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw250 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw185.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt47 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw214,pw234,pw214] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def pw251 := cornerPower qLo qHi (12726297/12800000:ℚ) (9908890936658,9908890936662) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (12673703/12800000:ℚ) (9844064429754,9844064429758) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (12473703/12800000:ℚ) (9598985296944,9598985296949) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (12273703/12800000:ℚ) (9356194116622,9356194116629) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw225,pw242,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (63851563/64000000:ℚ) (9963264463796,9963264463799) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (64148437/64000000:ℚ) (10036785409893,10036785409896) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (62148437/64000000:ℚ) (9545355411180,9545355411186) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw225,pw0,![pw255,pw256,pw257,pw257]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw82.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt49 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw234,pw82,pw82] (by decide +kernel) (gx:=gap17Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw258 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (15935381/16000000:ℚ) (9936063973094,9936063973097) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (15939619/16000000:ℚ) (9940252541866,9940252541869) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (15564619/16000000:ℚ) (9572156492148,9572156492154) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (15439619/16000000:ℚ) (9450600090625,9450600090631) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw225,pw258,![pw259,pw260,pw261,pw262]⟩

private def pw263 := cornerPower qLo qHi (63889961/64000000:ℚ) (9972762506008,9972762506011) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (63610039/64000000:ℚ) (9903598258722,9903598258726) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (64110039/64000000:ℚ) (10027264902181,10027264902185) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw258,![pw263,pw264,pw265,pw264]⟩

private def pw266 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw82.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt51 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw214,pw234,pw214] (by decide +kernel) (gx:=gap18Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def pw267 := cornerPower qLo qHi (25526297/25600000:ℚ) (9954406997876,9954406997880) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (25473703/25600000:ℚ) (9921919153274,9921919153278) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (25273703/25600000:ℚ) (9798735503562,9798735503566) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (25073703/25600000:ℚ) (9676120759988,9676120759994) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw242,pw258,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (127851563/128000000:ℚ) (9981625994684,9981625994687) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (128148437/128000000:ℚ) (10018386473733,10018386473737) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (126148437/128000000:ℚ) (9771701806199,9771701806204) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw242,pw0,![pw271,pw272,pw273,pw273]⟩

private def pw274 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw274.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw274 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt53 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw234,pw214,pw214] (by decide +kernel) (gx:=gap20Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 false check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 true check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 false check_1111111111110 check_1111111111111

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 true check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 false check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 true check_1111111110 check_1111111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (57/400:ℚ), (3/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(23976563/100000000:ℚ), (8358711/25000000:ℚ), (42588593/100000000:ℚ)], ![(19976563/100000000:ℚ), (8358711/25000000:ℚ), (46588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (9827461/25000000:ℚ), (42588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (8827461/25000000:ℚ), (46588593/100000000:ℚ)], ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)], ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (143/400:ℚ), (47/100:ℚ)]]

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

end HlawkaHalfThinBandBox100Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox1111Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(448443/500000:ℚ), (388749/1000000:ℚ), (-57127/200000:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)] ![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)] ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)] ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)] ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]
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

private def diagRadius : ℚ := (1/128:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (57127/200000:ℚ) (1372402532769,1372402532790) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (457127/200000:ℚ) (37069133874377,37069133874707) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1182521/2000000:ℚ) (4347885126053,4347885126080) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (817479/2000000:ℚ) (2421906909828,2421906909854) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (3182521/2000000:ℚ) (20881051640403,20881051640509) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (42149/125000:ℚ) (1785266949422,1785266949445) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (82851/125000:ℚ) (5210822363425,5210822363451) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (167149/125000:ℚ) (15849384186695,15849384186747) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (257127/400000:ℚ) (4963936160047,4963936160074) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (142873/400000:ℚ) (1955904698584,1955904698609) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/147:ℚ) (7081323792431,7081323792497) (by decide +kernel)

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_sharp box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_01 : RayRectangle := box_0.half false true

private def pw17 := cornerPower qLo qHi (388749/1000000:ℚ) (2236872362391,2236872362416) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1611251/1000000:ℚ) (21298347242106,21298347242217) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw17,pw17,pw18,pw17]⟩

private def pw19 := cornerPower qLo qHi (1388749/2000000:ℚ) (5609602078934,5609602078959) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (611251/2000000:ℚ) (1527723644967,1527723644989) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2611251/2000000:ℚ) (15260479343329,15260479343375) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw19,pw20,pw21,pw20]⟩

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_sharp box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw23,pw24,pw25] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half true false

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1068267/1600000:ℚ) (5271496342975,5271496343001) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (931733/1600000:ℚ) (4244295619189,4244295619217) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2268267/1600000:ℚ) (17387590766463,17387590766531) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw27,pw28,pw27,pw29]⟩

private def pw30 := cornerPower qLo qHi (5753791/8000000:ℚ) (5931096074758,5931096074781) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (4246209/8000000:ℚ) (3664332311429,3664332311457) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (2246209/8000000:ℚ) (1335585099238,1335585099259) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (3753791/8000000:ℚ) (3014045362037,3014045362064) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw34.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw34 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw15,pw37] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw38 := cornerPower qLo qHi (2976293/4000000:ℚ) (6259154698353,6259154698376) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3023707/4000000:ℚ) (6417928930957,6417928930979) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4976293/4000000:ℚ) (14136024111766,14136024111802) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw38,pw39,pw38,pw40]⟩

private def pw41 := cornerPower qLo qHi (5547563/8000000:ℚ) (5597709901014,5597709901038) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (4452437/8000000:ℚ) (3950384786982,3950384787009) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1547563/8000000:ℚ) (739982994931,739982994947) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (7547563/8000000:ℚ) (9118575795272,9118575795281) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (3079407/4000000:ℚ) (6606318613352,6606318613373) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (2920593/4000000:ℚ) (6074515353410,6074515353434) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1079407/4000000:ℚ) (1254165459710,1254165459731) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw45,pw46,pw47,pw45]⟩

private def pw48 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw48.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw49.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/91:ℚ) (8640856229289,8640856229325) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw51,pw52,pw53] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw54 := cornerPower qLo qHi (3182521/4000000:ℚ) (6960350546832,6960350546852) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (2817479/4000000:ℚ) (5738122442361,5738122442385) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (817479/4000000:ℚ) (807302303275,807302303291) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1182521/4000000:ℚ) (1449295042016,1449295042038) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw54,pw55,pw56,pw57]⟩

private def gap5Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw35,pw59,pw60] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw61 := cornerPower qLo qHi (448443/500000:ℚ) (8415701162927,8415701162940) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (551557/500000:ℚ) (11682928803034,11682928803049) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw61,pw62,pw61,pw61]⟩

private def pw63 := cornerPower qLo qHi (1845329/2000000:ℚ) (8802291599286,8802291599296) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (2154671/2000000:ℚ) (11253175074731,11253175074743) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (845329/2000000:ℚ) (2553979014141,2553979014167) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw63,pw64,pw65,pw65]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw48.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw68,pw69] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw70 := cornerPower qLo qHi (782741/1000000:ℚ) (6782482009074,6782482009094) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (717259/1000000:ℚ) (5905434843362,5905434843386) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (32741/1000000:ℚ) (44307414448,44307414453) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (532741/1000000:ℚ) (3685855525324,3685855525352) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (748443/800000:ℚ) (8997980424128,8997980424138) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (851557/800000:ℚ) (11040534645856,11040534645866) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (148443/800000:ℚ) (692710806871,692710806887) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw74,pw75,pw76,pw76]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw49.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw77,pw78,pw50] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw79 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (6873179/8000000:ℚ) (7861396941106,7861396941122) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7126821/8000000:ℚ) (8326148966080,8326148966094) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (873179/8000000:ℚ) (298735714781,298735714791) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2873179/8000000:ℚ) (1972985533796,1972985533821) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw26,pw79,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (6976293/8000000:ℚ) (8049145346586,8049145346601) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (7023707/8000000:ℚ) (8136023840587,8136023840601) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1023707/8000000:ℚ) (384383109656,384383109667) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (976293/8000000:ℚ) (356550627122,356550627133) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw79,![pw84,pw85,pw86,pw87]⟩

private def gap8Cap : ℚ := 4*(pw34.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw34 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw48.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_sharp box_101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt11 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw68,pw89,pw90] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw91 := cornerPower qLo qHi (948443/1000000:ℚ) (9195252733788,9195252733796) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1051557/1000000:ℚ) (10829395104207,10829395104216) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (51557/1000000:ℚ) (90996396749,90996396754) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw91,pw92,pw93,pw93]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_sharp box_101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw77,pw94,pw95] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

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

private def pw96 := cornerPower qLo qHi (167149/250000:ℚ) (5283128062245,5283128062271) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (82851/250000:ℚ) (1736940787807,1736940787830) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (207851/250000:ℚ) (7462858388563,7462858388581) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (42149/250000:ℚ) (595088983139,595088983154) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (5960019/8000000:ℚ) (6271546991793,6271546991816) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4039981/8000000:ℚ) (3386294485902,3386294485930) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (6039981/8000000:ℚ) (6405430596399,6405430596421) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (39981/8000000:ℚ) (2252302424,2252302427) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw100,pw101,pw102,pw103]⟩

private def gap11Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw104,pw105,pw13] (by decide +kernel) (gx:=gap11Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def pw106 := cornerPower qLo qHi (1171381/1600000:ℚ) (6100444968462,6100444968485) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (828619/1600000:ℚ) (3524301379551,3524301379579) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (371381/1600000:ℚ) (987774494881,987774494899) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw106,pw107,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (1617039/2000000:ℚ) (7139912706372,7139912706391) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1382961/2000000:ℚ) (5572591508634,5572591508659) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (882961/2000000:ℚ) (2736516580448,2736516580475) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (117039/2000000:ℚ) (111228911476,111228911483) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_sharp box_110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt11 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw114,pw104,pw115] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_110011 : RayRectangle := box_11001.half false true

private def pw116 := cornerPower qLo qHi (657127/800000:ℚ) (7321157228566,7321157228584) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (542873/800000:ℚ) (5408855750903,5408855750928) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (142873/800000:ℚ) (651968232860,651968232875) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw116,pw117,pw117,pw118]⟩

private def pw119 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_sharp box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw22,pw51,pw120] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw121 := cornerPower qLo qHi (3388749/4000000:ℚ) (7688649570925,7688649570941) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2611251/4000000:ℚ) (5086826447788,5086826447814) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (4611251/4000000:ℚ) (12528103605137,12528103605159) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw121,pw122,pw123,pw122]⟩

private def pw124 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw125 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_sharp box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt23 pt5 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw125,pw126,pw13] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw127 := cornerPower qLo qHi (6416599/8000000:ℚ) (7049920633576,7049920633595) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5583401/8000000:ℚ) (5655133443690,5655133443715) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (2583401/8000000:ℚ) (1667035387162,1667035387185) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1416599/8000000:ℚ) (643216163944,643216163958) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw34,pw12,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (140557/160000:ℚ) (8143631563110,8143631563124) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (139443/160000:ℚ) (8041570330937,8041570330951) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (39443/160000:ℚ) (1086688289317,1086688289336) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (557/160000:ℚ) (1269820969,1269820972) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw34,pw79,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw135.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw135 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt17 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw136,pw137,pw138] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw139 := cornerPower qLo qHi (7079407/8000000:ℚ) (8238524126195,8238524126209) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (6920593/8000000:ℚ) (7947524512055,7947524512070) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2920593/8000000:ℚ) (2024838451135,2024838451160) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (920593/8000000:ℚ) (324851470864,324851470874) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw26,pw79,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw143.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw143 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt22 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw88,pw144,pw94] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw145 := cornerPower qLo qHi (7639101/8000000:ℚ) (9294479886337,9294479886345) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8360899/8000000:ℚ) (10724390538577,10724390538585) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1360899/8000000:ℚ) (603594482168,603594482182) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw34,pw0,![pw145,pw146,pw147,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw150 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_sharp box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw149,pw49,pw150] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw151 := cornerPower qLo qHi (3845329/4000000:ℚ) (9394099560749,9394099560756) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4154671/4000000:ℚ) (10619764058227,10619764058234) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1154671/4000000:ℚ) (1395569560042,1395569560064) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw151,pw152,pw153,pw153]⟩

private def pw154 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw155 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_sharp box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw154,pw155,pw138] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw156 := cornerPower qLo qHi (7182521/8000000:ℚ) (8429523381239,8429523381251) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (6817479/8000000:ℚ) (7760660991280,7760660991296) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4817479/8000000:ℚ) (4475896768248,4475896768276) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2817479/8000000:ℚ) (1912707480785,1912707480810) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw12,pw79,![pw156,pw157,pw158,pw159]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt27 pt23 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw88,pw125,pw95] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw160 := cornerPower qLo qHi (1948443/2000000:ℚ) (9594512108321,9594512108327) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2051557/2000000:ℚ) (10411649249488,10411649249494) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1051557/2000000:ℚ) (3609798368069,3609798368096) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw160,pw161,pw162,pw162]⟩

private def pw163 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw164 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw154,pw164,pw104] (by decide +kernel) (gx:=gap4Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw165 := cornerPower qLo qHi (7388749/8000000:ℚ) (8816344725717,8816344725728) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (6611251/8000000:ℚ) (7391882490734,7391882490752) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (8611251/8000000:ℚ) (11237796798169,11237796798181) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw79,![pw165,pw166,pw167,pw166]⟩

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt30 pt24 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw124,pw168,pw119] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw169 := cornerPower qLo qHi (1457127/1600000:ℚ) (8622133414983,8622133414994) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1342873/1600000:ℚ) (7575443502391,7575443502408) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (942873/1600000:ℚ) (4325006465688,4325006465715) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw79,pw79,![pw169,pw170,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (3948443/4000000:ℚ) (9796481745152,9796481745157) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (4051557/4000000:ℚ) (10205058556717,10205058556722) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3051557/4000000:ℚ) (6511872333470,6511872333492) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw79,pw0,![pw172,pw173,pw174,pw174]⟩

private def pw175 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw176 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_sharp box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw176,pw105,pw51] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw177 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (15182521/16000000:ℚ) (9202392397982,9202392397990) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (14817479/16000000:ℚ) (8854180593427,8854180593437) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (12817479/16000000:ℚ) (7036239011260,7036239011280) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (10817479/16000000:ℚ) (5377321568827,5377321568853) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw79,pw177,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (15388749/16000000:ℚ) (9401295809443,9401295809450) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (14611251/16000000:ℚ) (8659659929945,8659659929956) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (16611251/16000000:ℚ) (10612236666075,10612236666082) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw177,![pw182,pw183,pw184,pw183]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw52.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_sharp box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw66,pw77,pw185] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw186 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30976293/32000000:ℚ) (9497722620638,9497722620644) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (31023707/32000000:ℚ) (9520774692720,9520774692726) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (25023707/32000000:ℚ) (6772182428894,6772182428915) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (23023707/32000000:ℚ) (5934585849762,5934585849786) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw79,pw186,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (31388749/32000000:ℚ) (9698942840921,9698942840926) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (30611251/32000000:ℚ) (9320935789995,9320935790002) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (32611251/32000000:ℚ) (10304440096638,10304440096643) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw186,![pw191,pw192,pw193,pw192]⟩

private def pw194 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw88.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw163,pw154,pw148] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw195 := cornerPower qLo qHi (31182521/32000000:ℚ) (9598138115130,9598138115135) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (30817479/32000000:ℚ) (9420659672215,9420659672222) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (28817479/32000000:ℚ) (8470201209972,8470201209985) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (26817479/32000000:ℚ) (7557577532461,7557577532478) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw177,pw186,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (7948443/8000000:ℚ) (9898047818660,9898047818664) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (8051557/8000000:ℚ) (10102337254456,10102337254460) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7051557/8000000:ℚ) (8187214781729,8187214781743) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw177,pw0,![pw199,pw200,pw201,pw201]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw66.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt34 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw202,pw68,pw136] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw203 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (62976293/64000000:ℚ) (9747667265866,9747667265871) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (63023707/64000000:ℚ) (9759301687630,9759301687635) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (57023707/64000000:ℚ) (8328264384918,8328264384932) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (55023707/64000000:ℚ) (7870072044851,7870072044867) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw177,pw203,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (63388749/64000000:ℚ) (9849046871280,9849046871284) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (62611251/64000000:ℚ) (9658265123952,9658265123957) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (64611251/64000000:ℚ) (10151798851779,10151798851783) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw203,![pw208,pw209,pw210,pw209]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw88.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw211 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw66.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw175,pw176,pw163] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw212 := cornerPower qLo qHi (63182521/64000000:ℚ) (9798308677001,9798308677006) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (62817479/64000000:ℚ) (9708734897704,9708734897709) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (60817479/64000000:ℚ) (9223390747724,9223390747732) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (58817479/64000000:ℚ) (8747294937615,8747294937626) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw186,pw203,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (15948443/16000000:ℚ) (9948975710742,9948975710745) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (16051557/16000000:ℚ) (10051120557388,10051120557391) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (15051557/16000000:ℚ) (9076896542329,9076896542338) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw186,pw0,![pw216,pw217,pw218,pw218]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw148.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw202,pw60,pw60] (by decide +kernel) (gx:=gap15Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw219 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (126976293/128000000:ℚ) (9873536125937,9873536125941) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (127023707/128000000:ℚ) (9879380299279,9879380299283) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (121023707/128000000:ℚ) (9150035442200,9150035442209) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (119023707/128000000:ℚ) (8911533330113,8911533330122) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw186,pw219,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (127388749/128000000:ℚ) (9924417510374,9924417510378) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (126611251/128000000:ℚ) (9828584394241,9828584394245) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (128611251/128000000:ℚ) (10075793919680,10075793919683) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw219,![pw224,pw225,pw226,pw225]⟩

private def pw227 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw148.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw175,pw202,pw175] (by decide +kernel) (gx:=gap16Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def pw228 := cornerPower qLo qHi (127182521/128000000:ℚ) (9898964752602,9898964752606) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (126817479/128000000:ℚ) (9853970266804,9853970266808) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (124817479/128000000:ℚ) (9608799419502,9608799419507) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (122817479/128000000:ℚ) (9365915912496,9365915912503) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw203,pw219,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (31948443/32000000:ℚ) (9974475813802,9974475813805) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (32051557/32000000:ℚ) (10025548253219,10025548253222) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (31051557/32000000:ℚ) (9534324614501,9534324614508) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw203,pw0,![pw232,pw233,pw234,pw234]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw163.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw202,pw163,pw163] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw235 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (254976293/256000000:ℚ) (9936693810479,9936693810483) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (255023707/256000000:ℚ) (9939622621237,9939622621240) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (249023707/256000000:ℚ) (9571535283458,9571535283464) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (247023707/256000000:ℚ) (9449981805224,9449981805231) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw203,pw235,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (255388749/256000000:ℚ) (9962182300217,9962182300220) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (254611251/256000000:ℚ) (9914155466521,9914155466524) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (256611251/256000000:ℚ) (10037870557250,10037870557254) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw235,![pw240,pw241,pw242,pw241]⟩

private def pw243 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw163.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt46 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw175,pw202,pw175] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def pw244 := cornerPower qLo qHi (255182521/256000000:ℚ) (9949435042974,9949435042977) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (254817479/256000000:ℚ) (9926886029715,9926886029718) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (252817479/256000000:ℚ) (9803679535050,9803679535055) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (250817479/256000000:ℚ) (9681041871382,9681041871387) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw219,pw235,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (63948443/64000000:ℚ) (9987234897516,9987234897519) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (64051557/64000000:ℚ) (10012771119236,10012771119239) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (63051557/64000000:ℚ) (9766137893206,9766137893210) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw219,pw0,![pw248,pw249,pw250,pw250]⟩

private def pw251 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw251.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw251 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt48 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw202,pw175,pw175] (by decide +kernel) (gx:=gap20Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half true false

private def pw252 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (510976293/512000000:ℚ) (9968328357572,9968328357575) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (511023707/512000000:ℚ) (9969794441920,9969794441923) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (505023707/512000000:ℚ) (9784902069217,9784902069221) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (503023707/512000000:ℚ) (9723555525479,9723555525484) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw219,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (511388749/512000000:ℚ) (9981084539649,9981084539652) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (510611251/512000000:ℚ) (9957043589264,9957043589267) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (512611251/512000000:ℚ) (10018928674713,10018928674716) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw252,![pw257,pw258,pw259,pw258]⟩

private def pw260 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw251.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw251 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw175,pw202,pw175] (by decide +kernel) (gx:=gap21Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half true true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half false false

private def pw261 := cornerPower qLo qHi (511182521/512000000:ℚ) (9974705696017,9974705696020) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (510817479/512000000:ℚ) (9963418262775,9963418262778) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (508817479/512000000:ℚ) (9901660193141,9901660193145) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (506817479/512000000:ℚ) (9840043961086,9840043961090) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw235,pw252,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (127948443/128000000:ℚ) (9993616696537,9993616696540) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (128051557/128000000:ℚ) (10006384807649,10006384807652) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (127051557/128000000:ℚ) (9882813640438,9882813640442) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw235,pw0,![pw265,pw266,pw267,pw267]⟩

private def pw268 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw268.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt52 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw202,pw175,pw175] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half false true

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_11111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 false check_11111111111111110 check_11111111111111111

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 true check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 false check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 true check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 false check_1111111111110 check_1111111111111

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 true check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 false check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 true check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 false check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 true check_11111110 check_11111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)], ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)], ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)], ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]]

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

end HlawkaHalfThinBandBox1111Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox1111Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(448443/500000:ℚ), (388749/1000000:ℚ), (-57127/200000:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)] ![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)] ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)] ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)] ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]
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

private def diagRadius : ℚ := (1/128:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (388749/1000000:ℚ) (2236872362391,2236872362416) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1611251/1000000:ℚ) (21298347242106,21298347242217) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (508137/2000000:ℚ) (1139906865201,1139906865221) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1491863/2000000:ℚ) (6283948329112,6283948329134) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (2508137/2000000:ℚ) (14316455542246,14316455542283) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (42149/125000:ℚ) (1785266949422,1785266949445) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (82851/125000:ℚ) (5210822363425,5210822363451) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (167149/125000:ℚ) (15849384186695,15849384186747) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (611251/2000000:ℚ) (1527723644967,1527723644989) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (1388749/2000000:ℚ) (5609602078934,5609602078959) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw10,pw11]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_sharp box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_01 : RayRectangle := box_0.half false true

private def pw17 := cornerPower qLo qHi (57127/200000:ℚ) (1372402532769,1372402532790) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (457127/200000:ℚ) (37069133874377,37069133874707) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw17,pw17,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (142873/400000:ℚ) (1955904698584,1955904698609) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (257127/400000:ℚ) (4963936160047,4963936160074) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (657127/400000:ℚ) (21963471685591,21963471685711) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw19,pw20,pw20,pw21]⟩

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (64/147:ℚ) (7081323792431,7081323792497) (by decide +kernel)

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_sharp box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw23,pw24,pw25] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half false false

private def pw26 := cornerPower qLo qHi (2301909/4000000:ℚ) (4165370450059,4165370450086) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (3698091/4000000:ℚ) (8830406124369,8830406124379) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (4301909/4000000:ℚ) (11222426284508,11222426284519) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw26,pw27,pw28,pw26]⟩

private def pw29 := cornerPower qLo qHi (279847/1000000:ℚ) (1328586940419,1328586940440) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (720153/1000000:ℚ) (5943244725150,5943244725174) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (779847/1000000:ℚ) (6742779500011,6742779500032) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (220153/1000000:ℚ) (908328939089,908328939107) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw29,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (2405023/4000000:ℚ) (4464956013503,4464956013530) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (3594977/4000000:ℚ) (8443353969532,8443353969545) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (405023/4000000:ℚ) (265232972394,265232972403) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw33,pw34,pw33,pw35]⟩

private def pw36 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw37.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (64/81:ℚ) (9068585876957,9068585876983) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw39,pw40,pw41] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def pw42 := cornerPower qLo qHi (3524411/8000000:ℚ) (2727394115425,2727394115452) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (6475589/8000000:ℚ) (7152921632985,7152921633004) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (5524411/8000000:ℚ) (5560728368354,5560728368379) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (475589/8000000:ℚ) (114040928414,114040928420) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw36,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (3730639/8000000:ℚ) (2984634863169,2984634863196) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (6269361/8000000:ℚ) (6795246821348,6795246821369) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1730639/8000000:ℚ) (883455307334,883455307351) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (4269361/8000000:ℚ) (3696049340334,3696049340361) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw36,![pw46,pw47,pw48,pw49]⟩

private def gap4Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap5Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt3 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw23] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half true true

private def pw54 := cornerPower qLo qHi (2508137/4000000:ℚ) (4772151847424,4772151847451) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (3491863/4000000:ℚ) (8062742358536,8062742358550) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (508137/4000000:ℚ) (379968955066,379968955077) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1491863/4000000:ℚ) (2094649443036,2094649443061) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw58.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw60,pw23,pw61] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw62 := cornerPower qLo qHi (82851/250000:ℚ) (1736940787807,1736940787830) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (167149/250000:ℚ) (5283128062245,5283128062271) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (42149/250000:ℚ) (595088983139,595088983154) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (292149/250000:ℚ) (12801048098142,12801048098166) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (3936867/8000000:ℚ) (3250332916718,3250332916746) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (6063133/8000000:ℚ) (6444389491134,6444389491156) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (2063133/8000000:ℚ) (1167212941134,1167212941154) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8063133/8000000:ℚ) (10125367684697,10125367684701) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw36,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_sharp box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw70,pw71,pw72] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10101 : RayRectangle := box_1010.half true true

private def box_101010 : RayRectangle := box_10101.half false false

private def pw73 := cornerPower qLo qHi (3833753/8000000:ℚ) (3116438741431,3116438741459) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (6166247/8000000:ℚ) (6618960118946,6618960118968) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (166247/8000000:ℚ) (21555606998,21555607002) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw36,pw36,![pw73,pw74,pw75,pw74]⟩

private def pw76 := cornerPower qLo qHi (1279847/2000000:ℚ) (4928562221602,4928562221628) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1720153/2000000:ℚ) (7874876091594,7874876091610) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (220153/2000000:ℚ) (302776313029,302776313039) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (1220153/2000000:ℚ) (4569220932556,4569220932584) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw36,pw12,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_sharp box_101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw80,pw81,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_101011 : RayRectangle := box_10101.half false true

private def pw82 := cornerPower qLo qHi (2611251/4000000:ℚ) (5086826447788,5086826447814) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (3388749/4000000:ℚ) (7688649570925,7688649570941) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1388749/4000000:ℚ) (1869867359643,1869867359667) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw82,pw83,pw84,pw83]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_sharp box_101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw80,pw22,pw86] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 false check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def pw87 := cornerPower qLo qHi (542873/800000:ℚ) (5408855750903,5408855750928) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (657127/800000:ℚ) (7321157228566,7321157228584) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (1057127/800000:ℚ) (15553903090550,15553903090599) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw87,pw88,pw88,pw89]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw37.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_sharp box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt16 pt5 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw92,pw93] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw94 := cornerPower qLo qHi (448443/500000:ℚ) (8415701162927,8415701162940) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (551557/500000:ℚ) (11682928803034,11682928803049) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw94,pw95,pw94,pw94]⟩

private def pw96 := cornerPower qLo qHi (1845329/2000000:ℚ) (8802291599286,8802291599296) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2154671/2000000:ℚ) (11253175074731,11253175074743) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (845329/2000000:ℚ) (2553979014141,2553979014167) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw96,pw97,pw98,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_sharp box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt18 pt8 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw99,pw100,pw60] (by decide +kernel) (gx:=gap2Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half false false

private def pw101 := cornerPower qLo qHi (122829/200000:ℚ) (4617611048805,4617611048832) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (177171/200000:ℚ) (8252238279147,8252238279161) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (72829/200000:ℚ) (2016676782622,2016676782647) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (27171/200000:ℚ) (422627134798,422627134810) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw36,pw12,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (748443/800000:ℚ) (8997980424128,8997980424138) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (851557/800000:ℚ) (11040534645856,11040534645866) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (148443/800000:ℚ) (692710806871,692710806887) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw36,pw0,![pw105,pw106,pw107,pw107]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw58.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw100,pw38,pw108] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def pw109 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1239759/1600000:ℚ) (6674420343147,6674420343168) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1560241/1600000:ℚ) (9609019169185,9609019169191) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (439759/1600000:ℚ) (1291178299018,1291178299038) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (39759/1600000:ℚ) (28617730828,28617730833) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw36,pw109,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (6301909/8000000:ℚ) (6851246268182,6851246268202) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (7698091/8000000:ℚ) (9408494091693,9408494091700) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (301909/8000000:ℚ) (55495695003,55495695008) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1698091/8000000:ℚ) (857266266184,857266266201) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw109,![pw114,pw115,pw116,pw117]⟩

private def gap9Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw37.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt11 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw118,pw119,pw119] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half true true

private def pw120 := cornerPower qLo qHi (948443/1000000:ℚ) (9195252733788,9195252733796) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1051557/1000000:ℚ) (10829395104207,10829395104216) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (51557/1000000:ℚ) (90996396749,90996396754) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw120,pw121,pw122,pw122]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_sharp box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt21 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw100,pw124,pw81] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def pw125 := cornerPower qLo qHi (6405023/8000000:ℚ) (7029772836784,7029772836804) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (7594977/8000000:ℚ) (9209534107153,9209534107161) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1594977/8000000:ℚ) (776237100233,776237100250) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (3594977/8000000:ℚ) (2814451323176,2814451323203) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw36,pw109,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw131 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_sharp box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt23 pt15 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw129,pw130,pw131] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw132 := cornerPower qLo qHi (3176733/4000000:ℚ) (6940297691795,6940297691815) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (3823267/4000000:ℚ) (9308817917696,9308817917704) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (323267/4000000:ℚ) (185537054502,185537054510) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1323267/4000000:ℚ) (1732065007988,1732065008011) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw50,pw109,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (7639101/8000000:ℚ) (9294479886337,9294479886345) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (8360899/8000000:ℚ) (10724390538577,10724390538585) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1360899/8000000:ℚ) (603594482168,603594482182) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw136,pw137,pw138,pw138]⟩

private def pw139 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw139.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw139 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw141 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_sharp box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw140,pw141,pw142] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw143 := cornerPower qLo qHi (3845329/4000000:ℚ) (9394099560749,9394099560756) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4154671/4000000:ℚ) (10619764058227,10619764058234) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1154671/4000000:ℚ) (1395569560042,1395569560064) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw36,pw0,![pw143,pw144,pw145,pw145]⟩

private def pw146 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw146.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw148 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_sharp box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw147,pw148,pw149] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw150 := cornerPower qLo qHi (6508137/8000000:ℚ) (7209988631162,7209988631181) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (7491863/8000000:ℚ) (9012148000158,9012148000167) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3491863/8000000:ℚ) (2687580786177,2687580786203) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (5491863/8000000:ℚ) (5508891427561,5508891427586) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw12,pw109,![pw150,pw151,pw152,pw153]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt25 pt16 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw123,pw108,pw91] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw154 := cornerPower qLo qHi (1948443/2000000:ℚ) (9594512108321,9594512108327) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2051557/2000000:ℚ) (10411649249488,10411649249494) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1051557/2000000:ℚ) (3609798368069,3609798368096) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw154,pw155,pw156,pw156]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw147,pw157,pw90] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw158 := cornerPower qLo qHi (1342873/1600000:ℚ) (7575443502391,7575443502408) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1457127/1600000:ℚ) (8622133414983,8622133414994) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1857127/1600000:ℚ) (12664304464674,12664304464697) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw109,![pw158,pw159,pw159,pw160]⟩

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw162 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw163 := cornerPower (2-qHi) (2-qLo) (64/85:ℚ) (8888965357682,8888965357712) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt29 pt17 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw39,pw162,pw163] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw164 := cornerPower qLo qHi (6611251/8000000:ℚ) (7391882490734,7391882490752) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7388749/8000000:ℚ) (8816344725717,8816344725728) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5388749/8000000:ℚ) (5345855490106,5345855490131) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw109,pw109,![pw164,pw165,pw166,pw165]⟩

private def pw167 := cornerPower qLo qHi (3948443/4000000:ℚ) (9796481745152,9796481745157) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4051557/4000000:ℚ) (10205058556717,10205058556722) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (3051557/4000000:ℚ) (6511872333470,6511872333492) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw109,pw0,![pw167,pw168,pw169,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw172 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_sharp box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw171,pw172,pw39] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw173 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (14508137/16000000:ℚ) (8562998807468,8562998807480) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (15491863/16000000:ℚ) (9501335085577,9501335085583) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (11491863/16000000:ℚ) (5918260325956,5918260325980) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (13491863/16000000:ℚ) (7631969068524,7631969068540) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw109,pw173,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (2942873/3200000:ℚ) (8756720913727,8756720913738) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3057127/3200000:ℚ) (9301647882397,9301647882404) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (3457127/3200000:ℚ) (11303158822786,11303158822798) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw173,![pw178,pw179,pw179,pw180]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_sharp box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt31 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw129,pw129,pw72] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw181 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (30301909/32000000:ℚ) (9172085741523,9172085741532) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (31698091/32000000:ℚ) (9850877414730,9850877414734) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (23698091/32000000:ℚ) (6212449274969,6212449274992) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (25698091/32000000:ℚ) (7063724027696,7063724027716) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw109,pw181,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (6142873/6400000:ℚ) (9370748770842,9370748770849) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (6257127/6400000:ℚ) (9648491890810,9648491890815) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6657127/6400000:ℚ) (10644217608782,10644217608790) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw181,![pw186,pw187,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw80.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw190 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw170,pw118,pw190] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw191 := cornerPower qLo qHi (30508137/32000000:ℚ) (9271220866438,9271220866446) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (31491863/32000000:ℚ) (9749490832845,9749490832850) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (27491863/32000000:ℚ) (7861010355072,7861010355087) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (29491863/32000000:ℚ) (8786514154113,8786514154123) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw173,pw181,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (7948443/8000000:ℚ) (9898047818660,9898047818664) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8051557/8000000:ℚ) (10102337254456,10102337254460) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (7051557/8000000:ℚ) (8187214781729,8187214781743) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw173,pw0,![pw195,pw196,pw197,pw197]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw39.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt33 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw86,pw198,pw162] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw199 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (62301909/64000000:ℚ) (9582742658659,9582742658664) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (63698091/64000000:ℚ) (9925335345110,9925335345113) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (55698091/64000000:ℚ) (8023500719575,8023500719590) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (57698091/64000000:ℚ) (8484911534757,8484911534769) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw173,pw199,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (12542873/12800000:ℚ) (9683487875540,9683487875545) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (12657127/12800000:ℚ) (9823665684437,9823665684442) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (13057127/12800000:ℚ) (10320253497577,10320253497582) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw199,![pw204,pw205,pw205,pw206]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw80.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw207 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw39.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt37 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw170,pw170,pw147] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw208 := cornerPower qLo qHi (62508137/64000000:ℚ) (9633066659523,9633066659528) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (63491863/64000000:ℚ) (9874452221196,9874452221200) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (59491863/64000000:ℚ) (8906789283633,8906789283643) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (61491863/64000000:ℚ) (9386017703700,9386017703707) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw181,pw199,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (15948443/16000000:ℚ) (9948975710742,9948975710745) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (16051557/16000000:ℚ) (10051120557388,10051120557391) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (15051557/16000000:ℚ) (9076896542329,9076896542338) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw181,pw0,![pw212,pw213,pw214,pw214]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw129.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw86,pw123,pw129] (by decide +kernel) (gx:=gap15Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw215 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (126301909/128000000:ℚ) (9790550920952,9790550920957) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (127698091/128000000:ℚ) (9962641857385,9962641857389) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (119698091/128000000:ℚ) (8991694447596,8991694447606) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (121698091/128000000:ℚ) (9230979555226,9230979555234) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw181,pw215,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (25342873/25600000:ℚ) (9841274309514,9841274309518) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (25457127/25600000:ℚ) (9911688116115,9911688116118) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (25857127/25600000:ℚ) (10159661019907,10159661019911) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw215,![pw220,pw221,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw129.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw170,pw171] (by decide +kernel) (gx:=gap16Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def pw224 := cornerPower qLo qHi (126508137/128000000:ℚ) (9815900523026,9815900523030) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (127491863/128000000:ℚ) (9937152933355,9937152933359) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (123491863/128000000:ℚ) (9447557739327,9447557739333) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (125491863/128000000:ℚ) (9691214221187,9691214221192) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw199,pw215,![pw224,pw225,pw226,pw227]⟩

private def pw228 := cornerPower qLo qHi (31948443/32000000:ℚ) (9974475813802,9974475813805) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (32051557/32000000:ℚ) (10025548253219,10025548253222) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (31051557/32000000:ℚ) (9534324614501,9534324614508) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw199,pw0,![pw228,pw229,pw230,pw230]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw118.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt43 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw86,pw118,pw118] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw231 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (254301909/256000000:ℚ) (9895070929278,9895070929282) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (255698091/256000000:ℚ) (9981314478065,9981314478068) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (247698091/256000000:ℚ) (9490904582076,9490904582083) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (249698091/256000000:ℚ) (9612651286348,9612651286354) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw199,pw231,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (50942873/51200000:ℚ) (9920519994450,9920519994453) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (51057127/51200000:ℚ) (9955807918628,9955807918631) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (51457127/51200000:ℚ) (10079713837037,10079713837040) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw231,![pw236,pw237,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw118.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt45 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw170,pw86] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def pw240 := cornerPower qLo qHi (254508137/256000000:ℚ) (9907792446180,9907792446183) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (255491863/256000000:ℚ) (9968558187487,9968558187490) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (251491863/256000000:ℚ) (9722330629545,9722330629550) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (253491863/256000000:ℚ) (9845160307307,9845160307311) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw215,pw231,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (63948443/64000000:ℚ) (9987234897516,9987234897519) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (64051557/64000000:ℚ) (10012771119236,10012771119239) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (63051557/64000000:ℚ) (9766137893206,9766137893210) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw215,pw0,![pw244,pw245,pw246,pw246]⟩

private def pw247 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw247.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw86,pw170,pw170] (by decide +kernel) (gx:=gap20Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half true false

private def pw248 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (510301909/512000000:ℚ) (9947484402610,9947484402614) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (511698091/512000000:ℚ) (9990655626770,9990655626773) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (503698091/512000000:ℚ) (9744225175556,9744225175560) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (505698091/512000000:ℚ) (9805619720719,9805619720723) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw215,pw248,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (102142873/102400000:ℚ) (9960230737799,9960230737803) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (102257127/102400000:ℚ) (9977894929700,9977894929703) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (102657127/102400000:ℚ) (10039827720016,10039827720019) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw248,![pw253,pw254,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw247.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw170,pw86] (by decide +kernel) (gx:=gap21Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half true true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half false false

private def pw257 := cornerPower qLo qHi (510508137/512000000:ℚ) (9953856817199,9953856817202) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (511491863/512000000:ℚ) (9984274525831,9984274525834) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (507491863/512000000:ℚ) (9860804597368,9860804597372) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (509491863/512000000:ℚ) (9922468681784,9922468681788) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw231,pw248,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (127948443/128000000:ℚ) (9993616696537,9993616696540) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (128051557/128000000:ℚ) (10006384807649,10006384807652) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (127051557/128000000:ℚ) (9882813640438,9882813640442) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw231,pw0,![pw261,pw262,pw263,pw263]⟩

private def pw264 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw264.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw264 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt51 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw86,pw170,pw170] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half false true

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_11111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 false check_11111111111111110 check_11111111111111111

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 true check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 false check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 true check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 false check_1111111111110 check_1111111111111

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 true check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 false check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 true check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 false check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)], ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)], ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)], ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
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

end HlawkaHalfThinBandBox1111Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (57/400:ℚ), (3/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(23976563/100000000:ℚ), (8358711/25000000:ℚ), (42588593/100000000:ℚ)], ![(19976563/100000000:ℚ), (8358711/25000000:ℚ), (46588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (9827461/25000000:ℚ), (42588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (8827461/25000000:ℚ), (46588593/100000000:ℚ)], ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)], ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (143/400:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)], ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)], ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)], ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)], ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)], ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)], ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox100Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox100Chart2.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox1111Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox1111Chart2.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 1 HlawkaHalfThinBandBox1111Chart1.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox1111Chart1.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

