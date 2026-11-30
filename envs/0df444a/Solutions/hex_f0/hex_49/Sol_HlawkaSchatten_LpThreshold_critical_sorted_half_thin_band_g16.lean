-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:56.534559+00:00
-- url     : https://prove2.me/submissions/46af0d4b-380f-43b6-93ce-0532acf6d3c5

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

namespace HlawkaHalfThinBandBox1111Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(448443/500000:ℚ), (388749/1000000:ℚ), (-57127/200000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)] ![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)] ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)] ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)] ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]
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

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (448443/500000:ℚ) (8415701162927,8415701162940) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (551557/500000:ℚ) (11682928803034,11682928803049) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (2301909/4000000:ℚ) (4165370450059,4165370450086) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3698091/4000000:ℚ) (8830406124369,8830406124379) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4301909/4000000:ℚ) (11222426284508,11222426284519) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (2976293/4000000:ℚ) (6259154698353,6259154698376) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3023707/4000000:ℚ) (6417928930957,6417928930979) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4976293/4000000:ℚ) (14136024111766,14136024111802) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (845329/2000000:ℚ) (2553979014141,2553979014167) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (1154671/2000000:ℚ) (4186708680131,4186708680159) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1845329/2000000:ℚ) (8802291599286,8802291599296) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_sharp box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw19 := cornerPower qLo qHi (1068267/1600000:ℚ) (5271496342975,5271496343001) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (931733/1600000:ℚ) (4244295619189,4244295619217) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2268267/1600000:ℚ) (17387590766463,17387590766531) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw19,pw20,pw19,pw21]⟩

private def pw22 := cornerPower qLo qHi (554013/1600000:ℚ) (1861942346733,1861942346757) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (645987/1600000:ℚ) (2375140399741,2375140399767) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1354013/1600000:ℚ) (7675289017693,7675289017709) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1754013/1600000:ℚ) (11568054638565,11568054638579) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/91:ℚ) (8640856229289,8640856229325) (by decide +kernel)

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_sharp box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw32 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (1182521/2000000:ℚ) (4347885126053,4347885126080) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (817479/2000000:ℚ) (2421906909828,2421906909854) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3182521/2000000:ℚ) (20881051640403,20881051640509) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw33,pw34,pw33,pw35]⟩

private def pw36 := cornerPower qLo qHi (1079407/4000000:ℚ) (1254165459710,1254165459731) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (920593/4000000:ℚ) (974554412594,974554412613) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (3079407/4000000:ℚ) (6606318613352,6606318613373) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (5079407/4000000:ℚ) (14603086203605,14603086203645) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw32,pw3,![pw36,pw37,pw38,pw39]⟩

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_sharp box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw43] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw44 := cornerPower qLo qHi (3318183/8000000:ℚ) (2478812809889,2478812809916) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (6681817/8000000:ℚ) (7517322938547,7517322938565) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (9318183/8000000:ℚ) (12734734487761,12734734487785) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw44,pw45,pw46,pw44]⟩

private def pw47 := cornerPower qLo qHi (2095681/8000000:ℚ) (1196532750636,1196532750656) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (3904319/8000000:ℚ) (3207844772618,3207844772645) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (8095681/8000000:ℚ) (10190225518092,10190225518096) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (6095681/8000000:ℚ) (6499306746964,6499306746986) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_sharp box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw30,pw52,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw53 := cornerPower qLo qHi (508137/2000000:ℚ) (1139906865201,1139906865221) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1491863/2000000:ℚ) (6283948329112,6283948329134) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (2508137/2000000:ℚ) (14316455542246,14316455542283) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw53,pw54,pw55,pw53]⟩

private def pw56 := cornerPower qLo qHi (405023/4000000:ℚ) (265232972394,265232972403) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1594977/4000000:ℚ) (2328711300704,2328711300729) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (4405023/4000000:ℚ) (11651751367672,11651751367687) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (2405023/4000000:ℚ) (4464956013503,4464956013530) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (64/81:ℚ) (9068585876957,9068585876983) (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_sharp box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw61,pw62,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw63 := cornerPower qLo qHi (148443/800000:ℚ) (692710806871,692710806887) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (251557/800000:ℚ) (1598195549894,1598195549917) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (748443/800000:ℚ) (8997980424128,8997980424138) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw63,pw64,pw65,pw65]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_sharp box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt9 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw51,pw67,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw68 := cornerPower qLo qHi (873179/8000000:ℚ) (298735714781,298735714791) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (1126821/8000000:ℚ) (447532272550,447532272562) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (6873179/8000000:ℚ) (7861396941106,7861396941122) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (8873179/8000000:ℚ) (11784367650366,11784367650382) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw32,pw13,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_sharp box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt7 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw73,pw30,pw74] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw75 := cornerPower qLo qHi (39759/1600000:ℚ) (28617730828,28617730833) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (360241/1600000:ℚ) (941226693520,941226693538) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1639759/1600000:ℚ) (10396706036373,10396706036379) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1239759/1600000:ℚ) (6674420343147,6674420343168) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_sharp box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw14,pw16,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw80 := cornerPower qLo qHi (67329/640000:ℚ) (281800555530,281800555540) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (172671/640000:ℚ) (1253772767270,1253772767290) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (627329/640000:ℚ) (9688024302301,9688024302306) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (547329/640000:ℚ) (7804248636574,7804248636590) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (460723/16000000:ℚ) (36147630390,36147630395) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1539277/16000000:ℚ) (244571053010,244571053019) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (14460723/16000000:ℚ) (8518686505427,8518686505439) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16460723/16000000:ℚ) (10460221530484,10460221530490) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw32,pw26,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw89.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_sharp box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw92,pw16] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw93 := cornerPower qLo qHi (535987/8000000:ℚ) (137833850471,137833850478) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1464013/8000000:ℚ) (677670759789,677670759805) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (7535987/8000000:ℚ) (9096419207895,9096419207904) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw93,pw94,pw95,pw95]⟩

private def pw96 := cornerPower qLo qHi (213661/16000000:ℚ) (10694356263,10694356267) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2213661/16000000:ℚ) (435013920899,435013920911) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (15786339/16000000:ℚ) (9789175275160,9789175275164) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (13786339/16000000:ℚ) (7897667467418,7897667467434) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw26,pw32,![pw96,pw97,pw98,pw99]⟩

private def gap4Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_sharp box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw101,pw102,pw103] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def pw104 := cornerPower qLo qHi (51557/1000000:ℚ) (90996396749,90996396754) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (948443/1000000:ℚ) (9195252733788,9195252733796) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw32,pw32,![pw104,pw104,pw105,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def pw107 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_sharp box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw90,pw107,pw102] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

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

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw108 := cornerPower qLo qHi (1753791/4000000:ℚ) (2706781585714,2706781585740) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (246209/4000000:ℚ) (120502771649,120502771656) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (7753791/4000000:ℚ) (28549859020958,28549859021163) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw108,pw109,pw108,pw110]⟩

private def pw111 := cornerPower qLo qHi (117039/1000000:ℚ) (333686734432,333686734443) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (617039/1000000:ℚ) (4652146227572,4652146227599) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1617039/1000000:ℚ) (21419738119016,21419738119128) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw111,pw111,pw112,pw113]⟩

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/125:ℚ) (7574188889997,7574188890054) (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_sharp box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw60,pw114,pw115] (by decide +kernel) (gx:=gap5Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw116 := cornerPower qLo qHi (1547563/8000000:ℚ) (739982994931,739982994947) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (452437/8000000:ℚ) (105368006342,105368006348) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (5547563/8000000:ℚ) (5597709901014,5597709901038) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (11547563/8000000:ℚ) (17891369399663,17891369399736) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (32741/1000000:ℚ) (44307414448,44307414453) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (782741/1000000:ℚ) (6782482009074,6782482009094) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (1282741/1000000:ℚ) (14838712559189,14838712559232) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw120,pw120,pw121,pw122]⟩

private def gap6Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_sharp box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt13 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw123,pw42,pw124] (by decide +kernel) (gx:=gap6Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw125 := cornerPower qLo qHi (1135107/16000000:ℚ) (150919809482,150919809489) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (864893/16000000:ℚ) (98085028071,98085028078) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (13135107/16000000:ℚ) (7314595599149,7314595599167) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (19135107/16000000:ℚ) (13279107357667,13279107357695) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (147/15625:ℚ) (6138598467,6138598471) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (108199/125000:ℚ) (7955066720326,7955066720341) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (139449/125000:ℚ) (11893077904661,11893077904678) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw129,pw129,pw130,pw131]⟩

private def gap7Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_sharp box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw132,pw15,pw133] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def pw134 := cornerPower qLo qHi (1436163/16000000:ℚ) (219117469666,219117469675) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (563837/16000000:ℚ) (49785482874,49785482879) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (14563837/16000000:ℚ) (8615163368862,8615163368873) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16563837/16000000:ℚ) (10564266931817,10564266931824) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw26,pw32,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw139 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_sharp box_01010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw100,pw103,pw139] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def pw140 := cornerPower qLo qHi (1023707/8000000:ℚ) (384383109656,384383109667) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (976293/8000000:ℚ) (356550627122,356550627133) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (6976293/8000000:ℚ) (8049145346586,8049145346601) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (8976293/8000000:ℚ) (12002156140902,12002156140920) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw140,pw141,pw142,pw143]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw89.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def pw145 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (64/83:ℚ) (8977244369436,8977244369464) (by decide +kernel)

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_sharp box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw89,pw145,pw146] (by decide +kernel) (gx:=gap8Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def pw147 := cornerPower qLo qHi (817479/4000000:ℚ) (807302303275,807302303291) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1182521/4000000:ℚ) (1449295042016,1449295042038) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3182521/4000000:ℚ) (6960350546832,6960350546852) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (5182521/4000000:ℚ) (15075727980285,15075727980330) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw147,pw148,pw149,pw150]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw152 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw153 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_sharp box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt27 pt21 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw152,pw153,pw154] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def pw155 := cornerPower qLo qHi (57127/200000:ℚ) (1372402532769,1372402532790) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (457127/200000:ℚ) (37069133874377,37069133874707) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw155,pw155,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (142873/400000:ℚ) (1955904698584,1955904698609) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (257127/400000:ℚ) (4963936160047,4963936160074) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (657127/400000:ℚ) (21963471685591,21963471685711) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw157,pw158,pw158,pw159]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw162 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw163 := cornerPower (2-qHi) (2-qLo) (64/147:ℚ) (7081323792431,7081323792497) (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_sharp box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw161,pw162,pw163] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw164 := cornerPower qLo qHi (269361/4000000:ℚ) (138950264229,138950264236) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (2269361/4000000:ℚ) (4072408449868,4072408449896) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5730639/4000000:ℚ) (17679944380234,17679944380305) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw164,pw165,pw166,pw164]⟩

private def pw167 := cornerPower qLo qHi (220153/1000000:ℚ) (908328939089,908328939107) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1279847/1000000:ℚ) (14785686664774,14785686664816) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (279847/1000000:ℚ) (1328586940419,1328586940440) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw167,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def pw171 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt31 pt11 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw28,pw170,pw171] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw172 := cornerPower qLo qHi (475589/8000000:ℚ) (114040928414,114040928420) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2475589/8000000:ℚ) (1558123816145,1558123816167) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (9524411/8000000:ℚ) (13184326907519,13184326907547) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (3524411/8000000:ℚ) (2727394115425,2727394115452) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (27171/200000:ℚ) (422627134798,422627134810) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (222829/200000:ℚ) (11868637320795,11868637320812) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (122829/200000:ℚ) (4617611048805,4617611048832) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw176,pw176,pw177,pw178]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_sharp box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt33 pt14 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw73,pw133,pw114] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw179 := cornerPower qLo qHi (177609/3200000:ℚ) (102278970417,102278970423) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (577609/3200000:ℚ) (663063281928,663063281943) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (3422391/3200000:ℚ) (11123684077158,11123684077169) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2222391/3200000:ℚ) (5611173092888,5611173092913) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (46853/500000:ℚ) (234579408285,234579408294) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (515647/500000:ℚ) (10500518550327,10500518550333) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (390647/500000:ℚ) (6762620001282,6762620001303) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw183,pw183,pw184,pw185]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_sharp box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt35 pt18 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw123,pw17,pw153] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw186 := cornerPower qLo qHi (1712957/32000000:ℚ) (96576864630,96576864636) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (3712957/32000000:ℚ) (329138310080,329138310091) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (32287043/32000000:ℚ) (10142545162642,10142545162646) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (26287043/32000000:ℚ) (7322023829610,7322023829628) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw26,pw88,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (2935459/32000000:ℚ) (226799806055,226799806064) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (935459/32000000:ℚ) (37022782344,37022782349) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (31064541/32000000:ℚ) (9540644179113,9540644179119) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (29064541/32000000:ℚ) (8585586128981,8585586128993) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw32,pw88,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap13Cap : ℚ := 4*(pw194.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw194 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_sharp box_100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt37 pt19 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw144,pw67,pw103] (by decide +kernel) (gx:=gap4Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def pw195 := cornerPower qLo qHi (2110547/16000000:ℚ) (403337809962,403337809974) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (110547/16000000:ℚ) (3763334145,3763334148) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (15889453/16000000:ℚ) (9890713475747,9890713475751) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (13889453/16000000:ℚ) (7991495921336,7991495921351) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw32,pw26,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw199.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw200 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_sharp box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt36 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw89,pw200,pw145] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def pw201 := cornerPower qLo qHi (1698091/8000000:ℚ) (857266266184,857266266201) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (301909/8000000:ℚ) (55495695003,55495695008) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (8301909/8000000:ℚ) (10604711243974,10604711243981) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (6301909/8000000:ℚ) (6851246268182,6851246268202) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw32,pw13,![pw201,pw202,pw203,pw204]⟩

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_sharp box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw90,pw139,pw153] (by decide +kernel) (gx:=gap2Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def pw205 := cornerPower qLo qHi (1491863/4000000:ℚ) (2094649443036,2094649443061) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (508137/4000000:ℚ) (379968955066,379968955077) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (4508137/4000000:ℚ) (12086996002058,12086996002076) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (2508137/4000000:ℚ) (4772151847424,4772151847451) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw32,pw3,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw210 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw210,pw74,pw162] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw211 := cornerPower qLo qHi (388749/1000000:ℚ) (2236872362391,2236872362416) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1611251/1000000:ℚ) (21298347242106,21298347242217) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw211,pw211,pw212,pw211]⟩

private def pw213 := cornerPower qLo qHi (1388749/2000000:ℚ) (5609602078934,5609602078959) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (611251/2000000:ℚ) (1527723644967,1527723644989) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2611251/2000000:ℚ) (15260479343329,15260479343375) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw213,pw214,pw215,pw214]⟩

private def pw216 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw217 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_sharp box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw51,pw154,pw217] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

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

private def pw218 := cornerPower qLo qHi (90443/1280000:ℚ) (149958008563,149958008571) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (10443/1280000:ℚ) (4897659366,4897659370) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (1189557/1280000:ℚ) (8903464343725,8903464343735) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1269557/1280000:ℚ) (9870998263458,9870998263461) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw88,pw32,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (354671/3200000:ℚ) (306088357026,306088357036) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (45329/3200000:ℚ) (11742560085,11742560088) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3045329/3200000:ℚ) (9244817176028,9244817176036) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw222,pw223,pw224,pw224]⟩

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_sharp box_1100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt38 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw199,pw92,pw107] (by decide +kernel) (gx:=gap13Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw225 := cornerPower qLo qHi (4157961/32000000:ℚ) (393818370681,393818370693) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (1842039/32000000:ℚ) (108363346625,108363346631) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (29842039/32000000:ℚ) (8952443396045,8952443396055) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (31842039/32000000:ℚ) (9921874828485,9921874828488) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw26,pw88,![pw225,pw226,pw227,pw228]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_sharp box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt26 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw199,pw103,pw200] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw229 := cornerPower qLo qHi (1360899/8000000:ℚ) (603594482168,603594482182) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (639101/8000000:ℚ) (182167618059,182167618066) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (7639101/8000000:ℚ) (9294479886337,9294479886345) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw229,pw230,pw231,pw231]⟩

private def pw232 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_sharp box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw138,pw107,pw107] (by decide +kernel) (gx:=gap7Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw233 := cornerPower qLo qHi (3333049/16000000:ℚ) (832145879158,832145879175) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (2666951/16000000:ℚ) (584430454272,584430454286) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (14666951/16000000:ℚ) (8712040633386,8712040633397) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (16666951/16000000:ℚ) (10668691910753,10668691910761) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_sharp box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt47 pt27 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw232,pw237,pw139] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def pw238 := cornerPower qLo qHi (4007433/16000000:ℚ) (1114385396567,1114385396586) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1992567/16000000:ℚ) (368191071550,368191071561) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (15992567/16000000:ℚ) (9992637859118,9992637859121) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (13992567/16000000:ℚ) (8085732733430,8085732733444) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw238,pw239,pw240,pw241]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_sharp box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw89,pw200,pw237] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw242 := cornerPower qLo qHi (1154671/4000000:ℚ) (1395569560042,1395569560064) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (845329/4000000:ℚ) (851326338046,851326338063) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (3845329/4000000:ℚ) (9394099560749,9394099560756) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw242,pw243,pw244,pw244]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_sharp box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw151,pw107,pw200] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw245 := cornerPower qLo qHi (4555551/16000000:ℚ) (1365455758703,1365455758724) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (5444449/16000000:ℚ) (1811233193797,1811233193821) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (13444449/16000000:ℚ) (7589502866046,7589502866063) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (19444449/16000000:ℚ) (13620960803816,13620960803847) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_sharp box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt48 pt28 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw249,pw145,pw146] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw250 := cornerPower qLo qHi (2920593/8000000:ℚ) (2024838451135,2024838451160) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3079407/8000000:ℚ) (2202106204449,2202106204474) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (7079407/8000000:ℚ) (8238524126195,8238524126209) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (9079407/8000000:ℚ) (12221413051548,12221413051567) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw255 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_sharp box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw254,pw237,pw255] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw256 := cornerPower qLo qHi (6578703/16000000:ℚ) (2444762333478,2444762333504) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3421297/16000000:ℚ) (867335915021,867335915038) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (17421297/16000000:ℚ) (11444083285441,11444083285455) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (11421297/16000000:ℚ) (5860764440996,5860764441020) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_sharp box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw151,pw260,pw153] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw261 := cornerPower qLo qHi (3594977/8000000:ℚ) (2814451323176,2814451323203) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (2405023/8000000:ℚ) (1488318671166,1488318671188) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (8405023/8000000:ℚ) (10814233252119,10814233252128) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (6405023/8000000:ℚ) (7029772836784,7029772836804) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_sharp box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw210,pw265,pw237] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw266 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (5904319/16000000:ℚ) (2059634782217,2059634782242) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (4095681/16000000:ℚ) (1153530082878,1153530082898) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (16095681/16000000:ℚ) (10094947389881,10094947389884) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (14095681/16000000:ℚ) (8180376652020,8180376652034) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw13,pw266,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (7126821/16000000:ℚ) (2775382988692,2775382988718) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (6873179/16000000:ℚ) (2620465647034,2620465647060) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (14873179/16000000:ℚ) (8906991694327,8906991694337) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (16873179/16000000:ℚ) (10878676704231,10878676704240) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw266,![pw271,pw272,pw273,pw274]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_sharp box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt55 pt52 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw66,pw67,pw260] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw275 := cornerPower qLo qHi (1051557/2000000:ℚ) (3609798368069,3609798368096) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (948443/2000000:ℚ) (3065084244594,3065084244621) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (1948443/2000000:ℚ) (9594512108321,9594512108327) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw275,pw276,pw277,pw277]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw209.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw278 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw279 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def pw280 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_sharp box_1100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt54 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw278,pw279,pw280,pw280] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw281 := cornerPower qLo qHi (828619/1600000:ℚ) (3524301379551,3524301379579) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1171381/1600000:ℚ) (6100444968462,6100444968485) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (2371381/1600000:ℚ) (18656945244459,18656945244540) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw281,pw282,pw282,pw283]⟩

private def pw284 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw285 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw286 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt52 pt30 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw278,pw284,pw285,pw286] (by decide +kernel) (gx:=gap11Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw287 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (882961/2000000:ℚ) (2736516580448,2736516580475) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (1117039/2000000:ℚ) (3972512346515,3972512346543) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1617039/2000000:ℚ) (7139912706372,7139912706391) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2617039/2000000:ℚ) (15314126714674,15314126714721) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw287,pw13,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (4817479/8000000:ℚ) (4475896768248,4475896768276) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5182521/8000000:ℚ) (5025242660106,5025242660132) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (7182521/8000000:ℚ) (8429523381239,8429523381251) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (9182521/8000000:ℚ) (12442131437499,12442131437520) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw287,pw3,![pw292,pw293,pw294,pw295]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw296 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt57 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw161,pw92,pw296] (by decide +kernel) (gx:=gap17Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw297 := cornerPower qLo qHi (542873/800000:ℚ) (5408855750903,5408855750928) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (657127/800000:ℚ) (7321157228566,7321157228584) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (1057127/800000:ℚ) (15553903090550,15553903090599) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw297,pw298,pw298,pw299]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw28.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw300 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw301 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw302 := cornerPower (2-qHi) (2-qLo) (64/95:ℚ) (8487952885579,8487952885618) (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_sharp box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw301,pw15,pw302] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def pw303 := cornerPower qLo qHi (6166247/8000000:ℚ) (6618960118946,6618960118968) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (3833753/8000000:ℚ) (3116438741431,3116438741459) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (9833753/8000000:ℚ) (13869445336361,13869445336394) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw303,pw304,pw305,pw304]⟩

private def pw306 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_sharp box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt54 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw279,pw296,pw306] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw307 := cornerPower qLo qHi (1220153/2000000:ℚ) (4569220932556,4569220932584) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (779847/2000000:ℚ) (2247593166669,2247593166694) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (2279847/2000000:ℚ) (12306820397342,12306820397363) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1279847/2000000:ℚ) (4928562221602,4928562221628) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw287,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (5491863/8000000:ℚ) (5508891427561,5508891427586) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (4508137/8000000:ℚ) (4028998667355,4028998667383) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (8508137/8000000:ℚ) (11025264309487,11025264309497) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (6508137/8000000:ℚ) (7209988631162,7209988631181) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw287,![pw311,pw312,pw313,pw314]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt63 pt57 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw51,pw260,pw92] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw315 := cornerPower qLo qHi (3388749/4000000:ℚ) (7688649570925,7688649570941) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (2611251/4000000:ℚ) (5086826447788,5086826447814) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4611251/4000000:ℚ) (12528103605137,12528103605159) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw315,pw316,pw317,pw316]⟩

private def pw318 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt62 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw161,pw318,pw301] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw319 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (9698091/16000000:ℚ) (4522470005204,4522470005231) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (8301909/16000000:ℚ) (3534903747990,3534903748018) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (16301909/16000000:ℚ) (10300717798885,10300717798890) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (14301909/16000000:ℚ) (8370880866667,8370880866680) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw3,pw319,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (10920593/16000000:ℚ) (5458789015703,5458789015728) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (11079407/16000000:ℚ) (5585145493256,5585145493281) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (15079407/16000000:ℚ) (9103530460230,9103530460239) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (17079407/16000000:ℚ) (11090168200857,11090168200868) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw287,pw319,![pw324,pw325,pw326,pw327]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw328 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_sharp box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt66 pt60 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw216,pw102,pw328] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw329 := cornerPower qLo qHi (5154671/8000000:ℚ) (4982508368238,4982508368265) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (4845329/8000000:ℚ) (4516977440422,4516977440449) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (7845329/8000000:ℚ) (9695302823725,9695302823730) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw319,pw319,![pw329,pw330,pw331,pw331]⟩

private def pw332 := cornerPower qLo qHi (11594977/16000000:ℚ) (6002647627698,6002647627722) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (10405023/16000000:ℚ) (5055999948409,5055999948435) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (16405023/16000000:ℚ) (10404176652784,10404176652790) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (14405023/16000000:ℚ) (8466738723381,8466738723394) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw319,pw287,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw336.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw336 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_sharp box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt64 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw161,pw17,pw92] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw337 := cornerPower qLo qHi (3051557/4000000:ℚ) (6511872333470,6511872333492) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (2948443/4000000:ℚ) (6166579974187,6166579974210) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3948443/4000000:ℚ) (9796481745152,9796481745157) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw287,pw287,![pw337,pw338,pw339,pw339]⟩

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_sharp box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt67 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw102,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw340 := cornerPower qLo qHi (1342873/1600000:ℚ) (7575443502391,7575443502408) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1457127/1600000:ℚ) (8622133414983,8622133414994) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1857127/1600000:ℚ) (12664304464674,12664304464697) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw287,![pw340,pw341,pw341,pw342]⟩

private def pw343 := cornerPower (2-qHi) (2-qLo) (64/85:ℚ) (8888965357682,8888965357712) (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_sharp box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt70 pt61 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw145,pw107,pw343] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw344 := cornerPower qLo qHi (14166247/16000000:ℚ) (8245380150354,8245380150368) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (11833753/16000000:ℚ) (6199746079763,6199746079786) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (17833753/16000000:ℚ) (11876482000988,11876482001005) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw319,pw0,![pw344,pw345,pw346,pw345]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt69 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw285,pw28,pw328,pw15] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw347 := cornerPower qLo qHi (7388749/8000000:ℚ) (8816344725717,8816344725728) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (6611251/8000000:ℚ) (7391882490734,7391882490752) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (8611251/8000000:ℚ) (11237796798169,11237796798181) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw287,pw0,![pw347,pw348,pw349,pw348]⟩

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw301,pw139,pw107] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw350 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (25698091/32000000:ℚ) (7063724027696,7063724027716) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (24301909/32000000:ℚ) (6465197323913,6465197323935) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (32301909/32000000:ℚ) (10149947864794,10149947864798) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (30301909/32000000:ℚ) (9172085741523,9172085741532) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw287,pw350,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (12817479/16000000:ℚ) (7036239011260,7036239011280) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (13182521/16000000:ℚ) (7356488490833,7356488490851) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (15182521/16000000:ℚ) (9202392397982,9202392397990) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (17182521/16000000:ℚ) (11196476589715,11196476589727) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw355,pw287,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (26920593/32000000:ℚ) (7603686899602,7603686899619) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (27079407/32000000:ℚ) (7674905834960,7674905834977) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (31079407/32000000:ℚ) (9547881647118,9547881647124) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (33079407/32000000:ℚ) (10539881380925,10539881380932) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw355,pw350,![pw360,pw361,pw362,pw363]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw28.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw28.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_sharp box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw42,pw67,pw17] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw364 := cornerPower qLo qHi (13491863/16000000:ℚ) (7631969068524,7631969068540) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (12508137/16000000:ℚ) (6768994398944,6768994398965) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (16508137/16000000:ℚ) (10508016605111,10508016605118) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (14508137/16000000:ℚ) (8562998807468,8562998807480) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw287,pw355,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (7051557/8000000:ℚ) (8187214781729,8187214781743) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (6948443/8000000:ℚ) (7998275364599,7998275364614) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (7948443/8000000:ℚ) (9898047818660,9898047818664) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw355,pw355,![pw368,pw369,pw370,pw370]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw306.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw306 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_sharp box_111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt77 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw285,pw153,pw200,pw200] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw371 := cornerPower qLo qHi (2942873/3200000:ℚ) (8756720913727,8756720913738) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (3057127/3200000:ℚ) (9301647882397,9301647882404) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (3457127/3200000:ℚ) (11303158822786,11303158822798) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw355,![pw371,pw372,pw372,pw373]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw153.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_sharp box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt78 pt71 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw237,pw107,pw52] (by decide +kernel) (gx:=gap24Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def pw374 := cornerPower qLo qHi (15388749/16000000:ℚ) (9401295809443,9401295809450) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (14611251/16000000:ℚ) (8659659929945,8659659929956) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (16611251/16000000:ℚ) (10612236666075,10612236666082) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw355,pw0,![pw374,pw375,pw376,pw375]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt73 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw145,pw17,pw107] (by decide +kernel) (gx:=gap21Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def pw377 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (57698091/64000000:ℚ) (8484911534757,8484911534769) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (56301909/64000000:ℚ) (8161800486365,8161800486379) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (64301909/64000000:ℚ) (10074870974095,10074870974098) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (62301909/64000000:ℚ) (9582742658659,9582742658664) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw355,pw377,![pw378,pw379,pw380,pw381]⟩

private def pw382 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (28817479/32000000:ℚ) (8470201209972,8470201209985) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (29182521/32000000:ℚ) (8640889153860,8640889153872) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (31182521/32000000:ℚ) (9598138115130,9598138115135) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (33182521/32000000:ℚ) (10592002080286,10592002080293) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw382,pw355,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (58920593/64000000:ℚ) (8771612865444,8771612865454) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (59079407/64000000:ℚ) (8809115539627,8809115539638) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (63079407/64000000:ℚ) (9772975865342,9772975865346) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (65079407/64000000:ℚ) (10268631150637,10268631150642) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw382,pw377,![pw387,pw388,pw389,pw390]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw153.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw391 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw153.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_sharp box_11111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw30,pw67,pw200] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def pw392 := cornerPower qLo qHi (29491863/32000000:ℚ) (8786514154113,8786514154123) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (28508137/32000000:ℚ) (8326543841552,8326543841566) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (32508137/32000000:ℚ) (10252847003244,10252847003249) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (30508137/32000000:ℚ) (9271220866438,9271220866446) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw355,pw382,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (15051557/16000000:ℚ) (9076896542329,9076896542338) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (14948443/16000000:ℚ) (8978536052381,8978536052391) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (15948443/16000000:ℚ) (9948975710742,9948975710745) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw382,pw382,![pw396,pw397,pw398,pw398]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw15.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_sharp box_11111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw30,pw102,pw102] (by decide +kernel) (gx:=gap25Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw399 := cornerPower qLo qHi (6142873/6400000:ℚ) (9370748770842,9370748770849) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (6257127/6400000:ℚ) (9648491890810,9648491890815) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (6657127/6400000:ℚ) (10644217608782,10644217608790) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw382,![pw399,pw400,pw400,pw401]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw30.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt85 pt79 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw92,pw107,pw265] (by decide +kernel) (gx:=gap28Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw402 := cornerPower qLo qHi (31388749/32000000:ℚ) (9698942840921,9698942840926) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (30611251/32000000:ℚ) (9320935789995,9320935790002) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (32611251/32000000:ℚ) (10304440096638,10304440096643) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw382,pw0,![pw402,pw403,pw404,pw403]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt80 pt85 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw237,pw200,pw107] (by decide +kernel) (gx:=gap25Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def pw405 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (121698091/128000000:ℚ) (9230979555226,9230979555234) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (120301909/128000000:ℚ) (9063692245541,9063692245550) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (128301909/128000000:ℚ) (10037409722371,10037409722375) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (126301909/128000000:ℚ) (9790550920952,9790550920957) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw382,pw405,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (60817479/64000000:ℚ) (9223390747724,9223390747732) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (61182521/64000000:ℚ) (9311289992966,9311289992974) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (63182521/64000000:ℚ) (9798308677001,9798308677006) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (65182521/64000000:ℚ) (10294430381687,10294430381692) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw410,pw382,![pw411,pw412,pw413,pw414]⟩

private def pw415 := cornerPower qLo qHi (122920593/128000000:ℚ) (9378382090416,9378382090423) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (123079407/128000000:ℚ) (9397594202238,9397594202245) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (127079407/128000000:ℚ) (9886247421866,9886247421870) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (129079407/128000000:ℚ) (10133987060177,10133987060180) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw410,pw405,![pw415,pw416,pw417,pw418]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw30.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw419 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw30.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_sharp box_1111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw237,pw67,pw102] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def pw420 := cornerPower qLo qHi (61491863/64000000:ℚ) (9386017703700,9386017703707) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (60508137/64000000:ℚ) (9149144750004,9149144750012) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (64508137/64000000:ℚ) (10126132232414,10126132232418) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (62508137/64000000:ℚ) (9633066659523,9633066659528) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw382,pw410,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (31051557/32000000:ℚ) (9534324614501,9534324614508) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (30948443/32000000:ℚ) (9484191928989,9484191928995) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (31948443/32000000:ℚ) (9974475813802,9974475813805) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw410,pw410,![pw424,pw425,pw426,pw426]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw103.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_sharp box_1111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt91 pt90 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw237,pw67,pw67] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def pw427 := cornerPower qLo qHi (12542873/12800000:ℚ) (9683487875540,9683487875545) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (12657127/12800000:ℚ) (9823665684437,9823665684442) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (13057127/12800000:ℚ) (10320253497577,10320253497582) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw410,![pw427,pw428,pw428,pw429]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw237.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt86 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw107,pw107,pw200] (by decide +kernel) (gx:=gap32Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw430 := cornerPower qLo qHi (63388749/64000000:ℚ) (9849046871280,9849046871284) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (62611251/64000000:ℚ) (9658265123952,9658265123957) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (64611251/64000000:ℚ) (10151798851779,10151798851783) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw410,pw0,![pw430,pw431,pw432,pw431]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt87 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw92,pw102,pw107] (by decide +kernel) (gx:=gap29Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def box_111111111111000 : RayRectangle := box_11111111111100.half true false

private def pw433 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (249698091/256000000:ℚ) (9612651286348,9612651286354) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (248301909/256000000:ℚ) (9527600641139,9527600641145) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (256301909/256000000:ℚ) (10018698416869,10018698416873) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (254301909/256000000:ℚ) (9895070929278,9895070929282) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw410,pw433,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (124817479/128000000:ℚ) (9608799419502,9608799419507) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (125182521/128000000:ℚ) (9653378050907,9653378050912) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (127182521/128000000:ℚ) (9898964752602,9898964752606) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (129182521/128000000:ℚ) (10146821043124,10146821043128) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw438,pw410,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower qLo qHi (250920593/256000000:ℚ) (9687350764073,9687350764078) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (251079407/256000000:ℚ) (9697070553971,9697070553976) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (255079407/256000000:ℚ) (9943063673507,9943063673510) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (257079407/256000000:ℚ) (10066911258568,10066911258571) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw438,pw433,![pw443,pw444,pw445,pw446]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw237.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw447 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw237.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_sharp box_111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw92,pw67,pw67] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111111111111001 : RayRectangle := box_11111111111100.half true true

private def pw448 := cornerPower qLo qHi (125491863/128000000:ℚ) (9691214221187,9691214221192) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (124508137/128000000:ℚ) (9571082469043,9571082469049) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (128508137/128000000:ℚ) (10062993179707,10062993179710) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (126508137/128000000:ℚ) (9815900523026,9815900523030) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw410,pw438,![pw448,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (63051557/64000000:ℚ) (9766137893206,9766137893210) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (62948443/64000000:ℚ) (9740835836004,9740835836008) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (63948443/64000000:ℚ) (9987234897516,9987234897519) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw438,pw438,![pw452,pw453,pw454,pw454]⟩

private def pw455 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw455.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw455 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_sharp box_111111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw92,pw67,pw67] (by decide +kernel) (gx:=gap33Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 true check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw456 := cornerPower qLo qHi (25342873/25600000:ℚ) (9841274309514,9841274309518) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (25457127/25600000:ℚ) (9911688116115,9911688116118) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (25857127/25600000:ℚ) (10159661019907,10159661019911) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw438,![pw456,pw457,pw457,pw458]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw92.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt99 pt93 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw107,pw107,pw102] (by decide +kernel) (gx:=gap36Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw459 := cornerPower qLo qHi (127388749/128000000:ℚ) (9924417510374,9924417510378) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (126611251/128000000:ℚ) (9828584394241,9828584394245) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (128611251/128000000:ℚ) (10075793919680,10075793919683) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw438,pw0,![pw459,pw460,pw461,pw460]⟩

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt94 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw107,pw67,pw107] (by decide +kernel) (gx:=gap33Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half true false

private def pw462 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (505698091/512000000:ℚ) (9805619720719,9805619720723) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (504301909/512000000:ℚ) (9762745742317,9762745742321) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (512301909/512000000:ℚ) (10009347596961,10009347596964) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (510301909/512000000:ℚ) (9947484402610,9947484402614) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw438,pw462,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (252817479/256000000:ℚ) (9803679535050,9803679535055) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (253182521/256000000:ℚ) (9826124925749,9826124925753) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (255182521/256000000:ℚ) (9949435042974,9949435042977) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (257182521/256000000:ℚ) (10073311797145,10073311797149) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw467,pw438,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (506920593/512000000:ℚ) (9843217237634,9843217237638) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (507079407/512000000:ℚ) (9848105389648,9848105389652) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (511079407/512000000:ℚ) (9971516838630,9971516838634) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (513079407/512000000:ℚ) (10033435043469,10033435043472) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw467,pw462,![pw472,pw473,pw474,pw475]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw92.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw476 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw92.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_sharp box_11111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw107,pw67,pw67] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half true true

private def pw477 := cornerPower qLo qHi (253491863/256000000:ℚ) (9845160307307,9845160307311) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (252508137/256000000:ℚ) (9784673811235,9784673811240) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (256508137/256000000:ℚ) (10031478340755,10031478340758) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (254508137/256000000:ℚ) (9907792446180,9907792446183) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw438,pw467,![pw477,pw478,pw479,pw480]⟩

private def pw481 := cornerPower qLo qHi (127051557/128000000:ℚ) (9882813640438,9882813640442) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (126948443/128000000:ℚ) (9870103974795,9870103974799) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (127948443/128000000:ℚ) (9993616696537,9993616696540) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw467,pw467,![pw481,pw482,pw483,pw483]⟩

private def pw484 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw484.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw484 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_sharp box_11111111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt105 pt104 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw107,pw67,pw67] (by decide +kernel) (gx:=gap37Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 true check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def pw485 := cornerPower qLo qHi (50942873/51200000:ℚ) (9920519994450,9920519994453) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (51057127/51200000:ℚ) (9955807918628,9955807918631) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (51457127/51200000:ℚ) (10079713837037,10079713837040) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw467,![pw485,pw486,pw486,pw487]⟩

private def pw488 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw488.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw488 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt106 pt100 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw107,pw107,pw67] (by decide +kernel) (gx:=gap40Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw489 := cornerPower qLo qHi (255388749/256000000:ℚ) (9962182300217,9962182300220) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (254611251/256000000:ℚ) (9914155466521,9914155466524) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (256611251/256000000:ℚ) (10037870557250,10037870557254) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw467,pw0,![pw489,pw490,pw491,pw490]⟩

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt101 pt106 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw107,pw67,pw107] (by decide +kernel) (gx:=gap37Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 false check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 true check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 false check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 true check_1111111111110 check_1111111111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)], ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)], ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)], ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox1111Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox00110Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(97401/100000:ℚ), (751179/1000000:ℚ), (-725189/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)] ![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)] ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)] ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)] ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]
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

private def diagRadius : ℚ := (1/1024:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (751179/1000000:ℚ) (6354157993632,6354157993654) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1248821/1000000:ℚ) (14221623840964,14221623841000) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1279527/4000000:ℚ) (1642203078132,1642203078155) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3279527/4000000:ℚ) (7299597555213,7299597555232) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4720473/4000000:ℚ) (13001673700886,13001673700912) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (725189/1000000:ℚ) (6009251734509,6009251734533) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2725189/1000000:ℚ) (48987731313384,48987731313910) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (1175567/4000000:ℚ) (1435809966258,1435809966280) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3175567/4000000:ℚ) (6936260603028,6936260603048) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (9175567/4000000:ℚ) (37281601165702,37281601166035) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw13 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw13.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw14 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/175:ℚ) (6586997780893,6586997780967) (by decide +kernel)

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_sharp box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw15,pw16,pw17] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def pw18 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (222831/2000000:ℚ) (308634546448,308634546458) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1777169/2000000:ℚ) (8292575154204,8292575154217) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2222831/2000000:ℚ) (11822585179582,11822585179598) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (1227547/4000000:ℚ) (1537728227375,1537728227397) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (3227547/4000000:ℚ) (7117073320318,7117073320337) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (772453/4000000:ℚ) (737970356523,737970356539) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (5227547/4000000:ℚ) (15283851155881,15283851155928) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw18,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (248821/2000000:ℚ) (367605790267,367605790278) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1751179/2000000:ℚ) (8101184579394,8101184579408) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw18,pw18,![pw26,pw27,pw26,pw27]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half false true

private def pw32 := cornerPower qLo qHi (274811/2000000:ℚ) (430297526236,430297526248) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (1725189/2000000:ℚ) (7911448447188,7911448447203) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (3725189/2000000:ℚ) (26799543843458,26799543843638) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw32,pw33,pw33,pw34]⟩

private def gap4Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (64/147:ℚ) (7081323792431,7081323792497) (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_sharp box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw29,pw36,pw37] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw38 := cornerPower qLo qHi (2616513/8000000:ℚ) (1701027610693,1701027610716) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7383487/8000000:ℚ) (8806395323108,8806395323118) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8616513/8000000:ℚ) (11248682648710,11248682648722) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (117913/1000000:ℚ) (337644821199,337644821209) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (882087/1000000:ℚ) (8196673696759,8196673696773) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (617913/1000000:ℚ) (4662594657032,4662594657059) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (382087/1000000:ℚ) (2176420727501,2176420727526) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw18,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (2668493/8000000:ℚ) (1754898362733,1754898362757) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (7331507/8000000:ℚ) (8708334420526,8708334420537) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (4668493/8000000:ℚ) (4258495872510,4258495872538) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1331507/8000000:ℚ) (583063623914,583063623928) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap5Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_sharp box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw51,pw52,pw53] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw54 := cornerPower qLo qHi (2720473/8000000:ℚ) (1809386487538,1809386487562) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (7279527/8000000:ℚ) (8610679371382,8610679371393) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (720473/8000000:ℚ) (220275220973,220275220982) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (5279527/8000000:ℚ) (5175141611197,5175141611223) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw18,pw12,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_sharp box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw58,pw59,pw29] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw60 := cornerPower qLo qHi (2170851/4000000:ℚ) (3795801057484,3795801057512) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3829149/4000000:ℚ) (9331526982785,9331526982793) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (4170851/4000000:ℚ) (10685389141988,10685389141996) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (2196841/4000000:ℚ) (3868080416812,3868080416840) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3803159/4000000:ℚ) (9231339862381,9231339862389) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (196841/4000000:ℚ) (84519540554,84519540559) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw63,pw64,pw63,pw65]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw66.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw69,pw70] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw71 := cornerPower qLo qHi (2694483/8000000:ℚ) (1782065564435,1782065564458) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (7305517/8000000:ℚ) (8659456089539,8659456089550) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (3305517/8000000:ℚ) (2463832648932,2463832648958) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw71,pw72,pw71,pw73]⟩

private def pw74 := cornerPower qLo qHi (552459/1000000:ℚ) (3904408481594,3904408481622) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (947541/1000000:ℚ) (9181396119496,9181396119504) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (302459/1000000:ℚ) (1502712489799,1502712489821) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (197541/1000000:ℚ) (764967792372,764967792388) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw74,pw75,pw76,pw77]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw66.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw78,pw79,pw80] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw81 := cornerPower qLo qHi (2222831/4000000:ℚ) (3940861726529,3940861726557) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (3777169/4000000:ℚ) (9131552443998,9131552444006) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (222831/4000000:ℚ) (102878182148,102878182154) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1777169/4000000:ℚ) (2764191718066,2764191718093) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw18,pw3,![pw81,pw82,pw83,pw84]⟩

private def gap8Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_sharp box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt11 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw78,pw50,pw85] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def pw86 := cornerPower qLo qHi (32727/250000:ℚ) (398496508680,398496508691) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (217273/250000:ℚ) (8006109069335,8006109069350) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (92273/250000:ℚ) (2060272301765,2060272301790) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (342273/250000:ℚ) (16452829865241,16452829865299) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw18,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (2772453/8000000:ℚ) (1864487061205,1864487061229) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (7227547/8000000:ℚ) (8513431375976,8513431375988) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (3227547/8000000:ℚ) (2372357773437,2372357773463) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (9227547/8000000:ℚ) (12538967516536,12538967516558) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw90,pw91,pw92,pw93]⟩

private def gap9Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_sharp box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw58,pw95,pw96] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10101 : RayRectangle := box_1010.half false true

private def pw97 := cornerPower qLo qHi (2824433/8000000:ℚ) (1920195291205,1920195291229) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (7175567/8000000:ℚ) (8416591646799,8416591646812) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (13175567/8000000:ℚ) (22051016167681,22051016167801) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw97,pw98,pw98,pw99]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw13.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_sharp box_10101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt7 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw100,pw100,pw101] (by decide +kernel) (gx:=gap10Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half false false

private def pw102 := cornerPower qLo qHi (2746463/8000000:ℚ) (1836860520805,1836860520829) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (7253537/8000000:ℚ) (8562004416469,8562004416481) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1253537/8000000:ℚ) (529882955674,529882955687) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw102,pw103,pw104,pw103]⟩

private def pw105 := cornerPower qLo qHi (1117913/2000000:ℚ) (3977439847361,3977439847389) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1882087/2000000:ℚ) (9081808978628,9081808978637) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (382087/2000000:ℚ) (725473575832,725473575848) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1382087/2000000:ℚ) (5567010696414,5567010696439) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_sharp box_101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt16 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw78,pw109,pw58] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half false true

private def pw110 := cornerPower qLo qHi (2248821/4000000:ℚ) (4014142542340,4014142542367) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3751179/4000000:ℚ) (9032165866827,9032165866837) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (1751179/4000000:ℚ) (2700394859796,2700394859823) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw110,pw111,pw112,pw111]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_sharp box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw78,pw113,pw114] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def pw115 := cornerPower qLo qHi (2274811/4000000:ℚ) (4087920460058,4087920460085) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (3725189/4000000:ℚ) (8933181281208,8933181281218) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (5725189/4000000:ℚ) (17653302031911,17653302031981) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw115,pw116,pw116,pw117]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw78,pw51,pw119] (by decide +kernel) (gx:=gap10Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw120 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (6066891/8000000:ℚ) (6450721465814,6450721465836) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (7933109/8000000:ℚ) (9867799812788,9867799812792) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (8066891/8000000:ℚ) (10132848379567,10132848379570) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw120,![pw121,pw122,pw123,pw121]⟩

private def pw124 := cornerPower qLo qHi (6118871/8000000:ℚ) (6538539362194,6538539362215) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7881129/8000000:ℚ) (9765518020771,9765518020776) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (4118871/8000000:ℚ) (3491697515312,3491697515340) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2118871/8000000:ℚ) (1217586058241,1217586058262) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw120,![pw124,pw125,pw126,pw127]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw13.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw129 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt24 pt13 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw128,pw129,pw14] (by decide +kernel) (gx:=gap1Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw130 := cornerPower qLo qHi (97401/100000:ℚ) (9591210945306,9591210945312) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (102599/100000:ℚ) (10415051932468,10415051932474) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw130,pw131,pw130,pw130]⟩

private def pw132 := cornerPower qLo qHi (392203/400000:ℚ) (9692817343661,9692817343666) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (407797/400000:ℚ) (10310705474120,10310705474125) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (192203/400000:ℚ) (3129728802364,3129728802392) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw132,pw133,pw134,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw135.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw137,pw138,pw136] (by decide +kernel) (gx:=gap1Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw139 := cornerPower qLo qHi (6144861/8000000:ℚ) (6582612462039,6582612462060) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (7855139/8000000:ℚ) (9714524753790,9714524753795) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2144861/8000000:ℚ) (1241342044702,1241342044723) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (144861/8000000:ℚ) (17329091448,17329091451) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw12,pw120,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw144 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt25 pt15 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw128,pw67,pw144] (by decide +kernel) (gx:=gap7Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw145 := cornerPower qLo qHi (157401/160000:ℚ) (9743768596373,9743768596378) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (162599/160000:ℚ) (10258677790960,10258677790965) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (37401/160000:ℚ) (998880173256,998880173274) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw145,pw146,pw147,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_sharp box_110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw137,pw148,pw149] (by decide +kernel) (gx:=gap7Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw150 := cornerPower qLo qHi (4432667/8000000:ℚ) (3922619475618,3922619475645) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (7567333/8000000:ℚ) (9156461764418,9156461764427) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1432667/8000000:ℚ) (654818006908,654818006923) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2567333/8000000:ℚ) (1650631666609,1650631666632) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw49,pw3,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (192433/250000:ℚ) (6604689965584,6604689965606) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (245067/250000:ℚ) (9689065086552,9689065086557) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (36183/250000:ℚ) (467225256784,467225256797) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (26317/250000:ℚ) (282082674398,282082674408) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw49,pw120,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw159 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw159.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_sharp box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw136,pw35,pw28] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def pw160 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (10590523/16000000:ℚ) (5199608424351,5199608424377) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (15409477/16000000:ℚ) (9421374335214,9421374335221) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (2590523/16000000:ℚ) (558108441878,558108441892) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (3409477/16000000:ℚ) (862591379015,862591379033) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw49,pw160,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (10616513/16000000:ℚ) (5219847469034,5219847469060) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15383487/16000000:ℚ) (9396201201143,9396201201150) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (616513/16000000:ℚ) (57356323618,57356323623) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (5383487/16000000:ℚ) (1779194722086,1779194722109) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw18,pw160,![pw165,pw166,pw167,pw168]⟩

private def gap14Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw13.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_sharp box_11011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt16 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw68,pw169,pw113] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11011011 : RayRectangle := box_1101101.half true true

private def box_110110110 : RayRectangle := box_11011011.half false false

private def pw170 := cornerPower qLo qHi (5301759/8000000:ℚ) (5209724319385,5209724319411) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (7698241/8000000:ℚ) (9408784661043,9408784661050) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (801759/8000000:ℚ) (260945208328,260945208338) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2198241/8000000:ℚ) (1290662716447,1290662716468) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw158,pw160,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (12328707/16000000:ℚ) (6615738945286,6615738945308) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (15671293/16000000:ℚ) (9676344501902,9676344501907) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1328707/16000000:ℚ) (193707158756,193707158764) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2671293/16000000:ℚ) (585939259987,585939260001) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw158,pw120,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw179 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw179.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw59.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw180 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw181 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_110110110 : CornerCheck form profiles criticalQ box_110110110 :=
  cornerCheck_sharp box_110110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw136,pw180,pw181] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110110111 : RayRectangle := box_11011011.half false true

private def pw182 := cornerPower qLo qHi (6170851/8000000:ℚ) (6626794739628,6626794739649) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (7829149/8000000:ℚ) (9663630086061,9663630086066) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (170851/8000000:ℚ) (22509393291,22509393295) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (1829149/8000000:ℚ) (964475499482,964475499500) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw18,pw120,![pw182,pw183,pw184,pw185]⟩

private def gap18Cap : ℚ := 4*(pw178.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw178 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw186 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_110110111 : CornerCheck form profiles criticalQ box_110110111 :=
  cornerCheck_sharp box_110110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw136,pw186,pw50] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_split box_11011011 false check_110110110 check_110110111

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw187 := cornerPower qLo qHi (1576609/1600000:ℚ) (9769281176792,9769281176797) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1623391/1600000:ℚ) (10232700392084,10232700392089) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (176609/1600000:ℚ) (304103246250,304103246260) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw49,pw0,![pw187,pw188,pw189,pw189]⟩

private def pw190 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw137,pw181,pw190] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw191 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (14040901/16000000:ℚ) (8130045825606,8130045825621) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (15959099/16000000:ℚ) (9959513709378,9959513709382) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2040901/16000000:ℚ) (382446891627,382446891639) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (40901/16000000:ℚ) (778332764,778332767) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw49,pw191,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (1756737/2000000:ℚ) (8141975011927,8141975011941) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (1993263/2000000:ℚ) (9946663163234,9946663163238) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (131737/2000000:ℚ) (134167883786,134167883793) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (118263/2000000:ℚ) (113078231067,113078231074) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw158,pw191,![pw196,pw197,pw198,pw199]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw135.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_sharp box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt38 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw200,pw180] (by decide +kernel) (gx:=gap16Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw201 := cornerPower qLo qHi (14066891/16000000:ℚ) (8153910652350,8153910652364) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15933109/16000000:ℚ) (9933818741551,9933818741554) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (66891/16000000:ℚ) (1697332062,1697332065) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1933109/16000000:ℚ) (350930043337,350930043348) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw18,pw191,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_sharp box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt39 pt36 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw205,pw190] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw206 := cornerPower qLo qHi (197401/200000:ℚ) (9794818370761,9794818370765) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (202599/200000:ℚ) (10206747309852,10206747309856) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (2599/200000:ℚ) (10242503991,10242503994) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw18,pw0,![pw206,pw207,pw208,pw208]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw36.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw209 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_sharp box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw209,pw159] (by decide +kernel) (gx:=gap14Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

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

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw210 := cornerPower qLo qHi (4458657/8000000:ℚ) (3959135196376,3959135196404) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (7541343/8000000:ℚ) (9106668176098,9106668176107) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (541343/8000000:ℚ) (140023259527,140023259534) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (4541343/8000000:ℚ) (4076136460140,4076136460167) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw49,pw3,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (10642503/16000000:ℚ) (5240115517439,5240115517465) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (15357497/16000000:ℚ) (9371052932867,9371052932875) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1357497/16000000:ℚ) (200401572920,200401572928) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (7357497/16000000:ℚ) (2919104738227,2919104738254) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw49,pw160,![pw214,pw215,pw216,pw217]⟩

private def gap21Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_sharp box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt33 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw68,pw205,pw118] (by decide +kernel) (gx:=gap21Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw218 := cornerPower qLo qHi (2657377/4000000:ℚ) (5229977869612,5229977869638) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (3842623/4000000:ℚ) (9383623957691,9383623957698) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (92623/4000000:ℚ) (25588545744,25588545748) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1592623/4000000:ℚ) (2323266285133,2323266285158) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw158,pw160,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (12354697/16000000:ℚ) (6637857345630,6637857345651) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (15645303/16000000:ℚ) (9650921841152,9650921841157) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (645303/16000000:ℚ) (61659152941,61659152946) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4645303/16000000:ℚ) (1408339088010,1408339088031) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw158,pw120,![pw222,pw223,pw224,pw225]⟩

private def gap22Cap : ℚ := 4*(pw178.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw178 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw226 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private theorem check_111000010 : CornerCheck form profiles criticalQ box_111000010 :=
  cornerCheck_sharp box_111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt36 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw136,pw226,pw95] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw227 := cornerPower qLo qHi (3091923/4000000:ℚ) (6648926760319,6648926760340) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3908077/4000000:ℚ) (9638219769302,9638219769307) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (408077/4000000:ℚ) (268409784979,268409784989) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1408077/4000000:ℚ) (1911281994661,1911281994685) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw49,pw120,![pw227,pw228,pw229,pw230]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw179.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_111000011 : CornerCheck form profiles criticalQ box_111000011 :=
  cornerCheck_sharp box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw136,pw186,pw231] (by decide +kernel) (gx:=gap23Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw232 := cornerPower qLo qHi (6196841/8000000:ℚ) (6671086003879,6671086003900) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (7803159/8000000:ℚ) (9612834153300,9612834153305) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1803159/8000000:ℚ) (942845565098,942845565116) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3803159/8000000:ℚ) (3077113287458,3077113287486) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw12,pw120,![pw232,pw233,pw234,pw235]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw159.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt46 pt21 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw136,pw190,pw236] (by decide +kernel) (gx:=gap24Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw237 := cornerPower qLo qHi (7039943/8000000:ℚ) (8165852744401,8165852744416) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (7960057/8000000:ℚ) (9920980446400,9920980446404) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (460057/8000000:ℚ) (108194537425,108194537431) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1460057/8000000:ℚ) (674770709110,674770709125) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw158,pw191,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_sharp box_111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt40 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw179,pw241] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw242 := cornerPower qLo qHi (14092881/16000000:ℚ) (8177801285609,8177801285623) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (15907119/16000000:ℚ) (9908148279858,9908148279861) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1907119/16000000:ℚ) (343481435220,343481435231) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (3907119/16000000:ℚ) (1070497258620,1070497258639) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw49,pw191,![pw242,pw243,pw244,pw245]⟩

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_sharp box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw159,pw94] (by decide +kernel) (gx:=gap23Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def pw246 := cornerPower qLo qHi (632203/640000:ℚ) (9807596192568,9807596192572) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (647797/640000:ℚ) (10193779892530,10193779892534) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (47797/640000:ℚ) (163718217327,163718217334) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw158,pw0,![pw246,pw247,pw248,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_111001010 : CornerCheck form profiles criticalQ box_111001010 :=
  cornerCheck_sharp box_111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw249,pw169] (by decide +kernel) (gx:=gap22Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111001011 : RayRectangle := box_11100101.half false true

private def pw250 := cornerPower qLo qHi (1581807/1600000:ℚ) (9820380161458,9820380161462) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (1618193/1600000:ℚ) (10180818560438,10180818560442) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (218193/1600000:ℚ) (425172301848,425172301860) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw49,pw0,![pw250,pw251,pw252,pw252]⟩

private theorem check_111001011 : CornerCheck form profiles criticalQ box_111001011 :=
  cornerCheck_sharp box_111001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw209,pw66] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw253 := cornerPower qLo qHi (14118871/16000000:ℚ) (8201717705618,8201717705632) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (15881129/16000000:ℚ) (9882502340909,9882502340913) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3881129/16000000:ℚ) (1059232869724,1059232869743) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (5881129/16000000:ℚ) (2046827980497,2046827980522) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw12,pw191,![pw253,pw254,pw255,pw256]⟩

private theorem check_11100110 : CornerCheck form profiles criticalQ box_11100110 :=
  cornerCheck_sharp box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt49 pt47 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw66,pw149] (by decide +kernel) (gx:=gap24Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw257 := cornerPower qLo qHi (792203/800000:ℚ) (9845966532102,9845966532106) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (807797/800000:ℚ) (10154914160056,10154914160060) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (207797/800000:ℚ) (1180545072280,1180545072300) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw257,pw258,pw259,pw259]⟩

private def pw260 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private theorem check_11100111 : CornerCheck form profiles criticalQ box_11100111 :=
  cornerCheck_sharp box_11100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw144,pw260] (by decide +kernel) (gx:=gap24Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw261 := cornerPower qLo qHi (6222831/8000000:ℚ) (6715486064846,6715486064867) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (7777169/8000000:ℚ) (9562137091863,9562137091869) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (3777169/8000000:ℚ) (3043850814664,3043850814691) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (5777169/8000000:ℚ) (5969336501363,5969336501387) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw120,![pw261,pw262,pw263,pw264]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt47 pt22 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw136,pw149,pw78] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw265 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (1552459/2000000:ℚ) (6693272446601,6693272446622) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (1947541/2000000:ℚ) (9587473255119,9587473255124) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (697541/2000000:ℚ) (1883400357821,1883400357845) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1197541/2000000:ℚ) (4435739973099,4435739973126) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw265,pw120,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (14144861/16000000:ℚ) (8225659892668,8225659892681) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (15855139/16000000:ℚ) (9856880941353,9856880941357) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (5855139/16000000:ℚ) (2032509930951,2032509930975) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (7855139/16000000:ℚ) (3238174917928,3238174917956) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw265,pw191,![pw270,pw271,pw272,pw273]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw66.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw274 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_sharp box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt52 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw260,pw274] (by decide +kernel) (gx:=gap25Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw275 := cornerPower qLo qHi (14170851/16000000:ℚ) (8249627827096,8249627827110) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (15829149/16000000:ℚ) (9831284097877,9831284097881) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (7829149/16000000:ℚ) (3221210028685,3221210028712) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (9829149/16000000:ℚ) (4619718293414,4619718293441) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw191,![pw275,pw276,pw277,pw278]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw260.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw260 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw279 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_sharp box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw13,pw279] (by decide +kernel) (gx:=gap26Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw280 := cornerPower qLo qHi (317401/320000:ℚ) (9871577465951,9871577465955) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (322599/320000:ℚ) (10129034124955,10129034124959) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (122599/320000:ℚ) (2185771150392,2185771150418) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw265,pw0,![pw280,pw281,pw282,pw282]⟩

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_sharp box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw53,pw13] (by decide +kernel) (gx:=gap25Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw283 := cornerPower qLo qHi (397401/400000:ℚ) (9897212946302,9897212946306) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (402599/400000:ℚ) (10103178471422,10103178471426) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (202599/400000:ℚ) (3402249103282,3402249103310) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw283,pw284,pw285,pw285]⟩

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_sharp box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw148,pw59] (by decide +kernel) (gx:=gap26Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw286 := cornerPower qLo qHi (6274811/8000000:ℚ) (6804611822748,6804611822768) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (7725189/8000000:ℚ) (9461040131609,9461040131615) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (9725189/8000000:ℚ) (13627544219421,13627544219452) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw120,![pw286,pw287,pw287,pw288]⟩

private def pw289 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw290 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt54 pt23 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw289,pw136,pw68,pw290] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw291 := cornerPower qLo qHi (6248821/8000000:ℚ) (6759994733706,6759994733727) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (7751179/8000000:ℚ) (9511539038749,9511539038756) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5751179/8000000:ℚ) (5926829146218,5926829146242) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw120,pw120,![pw291,pw292,pw293,pw292]⟩

private def pw294 := cornerPower qLo qHi (14222831/16000000:ℚ) (8297640859704,8297640859718) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (15777169/16000000:ℚ) (9780164146106,9780164146110) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (11777169/16000000:ℚ) (6152826313420,6152826313443) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (13777169/16000000:ℚ) (7889343052630,7889343052646) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw120,pw191,![pw294,pw295,pw296,pw297]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw128,pw135,pw136] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half false false

private def pw298 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (30066891/32000000:ℚ) (9059591348392,9059591348401) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (31933109/32000000:ℚ) (9966889097229,9966889097232) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (15933109/32000000:ℚ) (3311272913848,3311272913876) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (17933109/32000000:ℚ) (3993841473231,3993841473259) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw298,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (14196841/16000000:ℚ) (8273621489295,8273621489308) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15803159/16000000:ℚ) (9805711827206,9805711827210) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (9803159/16000000:ℚ) (4600372403073,4600372403100) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (11803159/16000000:ℚ) (6174361029961,6174361029984) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw160,pw191,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (30118871/32000000:ℚ) (9084428102792,9084428102801) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (31881129/32000000:ℚ) (9941187102624,9941187102627) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (19881129/32000000:ℚ) (4702990368996,4702990369022) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (21881129/32000000:ℚ) (5474620146658,5474620146684) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw160,pw298,![pw307,pw308,pw309,pw310]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw36.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_sharp box_111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw128,pw59,pw135] (by decide +kernel) (gx:=gap15Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half false true

private def pw311 := cornerPower qLo qHi (30170851/32000000:ℚ) (9109289943680,9109289943689) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (31829149/32000000:ℚ) (9915509609396,9915509609399) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (23829149/32000000:ℚ) (6266991568358,6266991568380) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (25829149/32000000:ℚ) (7120906411523,7120906411543) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw120,pw298,![pw311,pw312,pw313,pw314]⟩

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_sharp box_111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw128,pw135,pw36] (by decide +kernel) (gx:=gap17Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 false check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def box_111110110 : RayRectangle := box_11111011.half false false

private def pw315 := cornerPower qLo qHi (1592203/1600000:ℚ) (9922872956489,9922872956493) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (1607797/1600000:ℚ) (10077347215780,10077347215784) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1007797/1600000:ℚ) (4806441462106,4806441462132) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw160,pw0,![pw315,pw316,pw317,pw317]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw51.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw318 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw319 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_sharp box_111110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt59 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw318,pw319] (by decide +kernel) (gx:=gap15Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half false true

private def pw320 := cornerPower qLo qHi (797401/800000:ℚ) (9948557479887,9948557479890) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (802599/800000:ℚ) (10051540374390,10051540374393) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (602599/800000:ℚ) (6381929610841,6381929610863) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw120,pw0,![pw320,pw321,pw322,pw322]⟩

private def pw323 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_sharp box_111110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw14,pw323] (by decide +kernel) (gx:=gap17Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 false check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw324 := cornerPower qLo qHi (14274811/16000000:ℚ) (8345756647176,8345756647189) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (15725189/16000000:ℚ) (9729142619871,9729142619876) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (17725189/16000000:ℚ) (11762095363758,11762095363774) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw191,![pw324,pw325,pw325,pw326]⟩

private def pw327 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_sharp box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw128,pw136,pw327] (by decide +kernel) (gx:=gap12Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def box_111111100 : RayRectangle := box_11111110.half false false

private def pw328 := cornerPower qLo qHi (14248821/16000000:ℚ) (8321685918817,8321685918830) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (15751179/16000000:ℚ) (9754641071380,9754641071385) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (13751179/16000000:ℚ) (7865767256120,7865767256136) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw191,pw191,![pw328,pw329,pw330,pw329]⟩

private def pw331 := cornerPower qLo qHi (30222831/32000000:ℚ) (9134176853107,9134176853116) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (31777169/32000000:ℚ) (9889856634143,9889856634147) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (27777169/32000000:ℚ) (7990703923835,7990703923850) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (29777169/32000000:ℚ) (8921618637122,8921618637132) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw191,pw298,![pw331,pw332,pw333,pw334]⟩

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_sharp box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt66 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw128,pw36,pw128] (by decide +kernel) (gx:=gap19Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half false true

private def pw335 := cornerPower qLo qHi (30274811/32000000:ℚ) (9159088813171,9159088813179) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (31725189/32000000:ℚ) (9864228193503,9864228193507) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (33725189/32000000:ℚ) (10867862643604,10867862643613) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw298,![pw335,pw336,pw336,pw337]⟩

private def pw338 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt69 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw128,pw128,pw338] (by decide +kernel) (gx:=gap20Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 false check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def pw339 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (62066891/64000000:ℚ) (9525511977876,9525511977882) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (63933109/64000000:ℚ) (9983439482430,9983439482433) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (47933109/64000000:ℚ) (6324364221871,6324364221893) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (49933109/64000000:ℚ) (6747683848162,6747683848183) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw120,pw339,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (62170851/64000000:ℚ) (9550812311972,9550812311978) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (63829149/64000000:ℚ) (9957721731658,9957721731661) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (55829149/64000000:ℚ) (8053444373809,8053444373824) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (57829149/64000000:ℚ) (8515478810967,8515478810979) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw191,pw339,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw51.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_sharp box_1111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw128,pw36,pw51] (by decide +kernel) (gx:=gap19Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def pw349 := cornerPower qLo qHi (1597401/1600000:ℚ) (9974266499906,9974266499910) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1602599/1600000:ℚ) (10025757963651,10025757963654) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1402599/1600000:ℚ) (8116365739128,8116365739142) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw191,pw0,![pw349,pw350,pw351,pw351]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw68.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt68 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw29,pw100] (by decide +kernel) (gx:=gap19Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw352 := cornerPower qLo qHi (62274811/64000000:ℚ) (9576137405822,9576137405828) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (63725189/64000000:ℚ) (9932028471603,9932028471607) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (65725189/64000000:ℚ) (10430599738914,10430599738920) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw339,![pw352,pw353,pw353,pw354]⟩

private def pw355 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt74 pt72 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw128,pw128,pw355] (by decide +kernel) (gx:=gap20Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw356 := cornerPower qLo qHi (62222831/64000000:ℚ) (9563471765002,9563471765007) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (63777169/64000000:ℚ) (9944872039256,9944872039259) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (59777169/64000000:ℚ) (8974584935603,8974584935613) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (61777169/64000000:ℚ) (9455134275845,9455134275852) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw298,pw339,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (3197401/3200000:ℚ) (9987130190976,9987130190979) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (3202599/3200000:ℚ) (10012875924910,10012875924913) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3002599/3200000:ℚ) (9040065939273,9040065939282) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw298,pw0,![pw360,pw361,pw362,pw362]⟩

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt75 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw78,pw68] (by decide +kernel) (gx:=gap27Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw363 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (126170851/128000000:ℚ) (9774453811455,9774453811460) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (127829149/128000000:ℚ) (9978852602159,9978852602162) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (119829149/128000000:ℚ) (9007303476282,9007303476291) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (121829149/128000000:ℚ) (9246740538260,9246740538268) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw298,pw363,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (126274811/128000000:ℚ) (9787221825930,9787221825935) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (127725189/128000000:ℚ) (9965992848656,9965992848659) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (129725189/128000000:ℚ) (10214462415318,10214462415323) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw363,![pw368,pw369,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw68.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw128,pw137] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def pw372 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (254066891/256000000:ℚ) (9880580809105,9880580809109) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (255933109/256000000:ℚ) (9995858920937,9995858920940) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (239933109/256000000:ℚ) (9023679220100,9023679220109) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (241933109/256000000:ℚ) (9143187713353,9143187713362) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw298,pw372,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (126222831/128000000:ℚ) (9780837049758,9780837049762) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (127777169/128000000:ℚ) (9972421960368,9972421960372) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (123777169/128000000:ℚ) (9482175931157,9482175931164) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (125777169/128000000:ℚ) (9726158905688,9726158905692) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw339,pw363,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (254170851/256000000:ℚ) (9886989534060,9886989534064) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (255829149/256000000:ℚ) (9989424235734,9989424235737) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (247829149/256000000:ℚ) (9498864978091,9498864978097) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (249829149/256000000:ℚ) (9620649208150,9620649208155) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw339,pw372,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw136.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_sharp box_11111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw68,pw136] (by decide +kernel) (gx:=gap29Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw386 := cornerPower qLo qHi (254274811/256000000:ℚ) (9893399792545,9893399792549) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (255725189/256000000:ℚ) (9982991079928,9982991079931) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (257725189/256000000:ℚ) (10107021264957,10107021264961) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw372,![pw386,pw387,pw387,pw388]⟩

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt83 pt80 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw128,pw138] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw389 := cornerPower qLo qHi (6397401/6400000:ℚ) (9993564330872,9993564330875) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (6402599/6400000:ℚ) (10006437198097,10006437198100) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (6202599/6400000:ℚ) (9515564853871,9515564853878) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw339,pw0,![pw389,pw390,pw391,pw391]⟩

private def pw392 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw392.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw392 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt78 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw136,pw136] (by decide +kernel) (gx:=gap29Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw393 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (510066891/512000000:ℚ) (9940224217669,9940224217673) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (511933109/512000000:ℚ) (9997929381339,9997929381342) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (495933109/512000000:ℚ) (9507213562687,9507213562693) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (497933109/512000000:ℚ) (9568053786819,9568053786825) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw339,pw393,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (510274811/512000000:ℚ) (9946647190391,9946647190394) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (511725189/512000000:ℚ) (9991494204161,9991494204164) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (513725189/512000000:ℚ) (10053458073807,10053458073810) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw0,pw393,![pw398,pw399,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw392.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw392 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt86 pt84 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw128,pw138] (by decide +kernel) (gx:=gap30Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw402 := cornerPower qLo qHi (510170851/512000000:ℚ) (9943435512624,9943435512628) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (511829149/512000000:ℚ) (9994711601602,9994711601605) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (503829149/512000000:ℚ) (9748243940285,9748243940290) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (505829149/512000000:ℚ) (9809647810828,9809647810832) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw363,pw393,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (12797401/12800000:ℚ) (9996781974298,9996781974301) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (12802599/12800000:ℚ) (10003218407942,10003218407945) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (12602599/12800000:ℚ) (9756672734983,9756672734987) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw363,pw0,![pw406,pw407,pw408,pw408]⟩

private def pw409 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw409.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt85 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw128,pw128] (by decide +kernel) (gx:=gap31Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw410 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (1022066891/1024000000:ℚ) (9970095575118,9970095575121) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (1023933109/1024000000:ℚ) (9998964670887,9998964670890) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (1007933109/1024000000:ℚ) (9752458001559,9752458001564) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (1009933109/1024000000:ℚ) (9783147039128,9783147039133) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw363,pw410,![pw411,pw412,pw413,pw414]⟩

private def pw415 := cornerPower qLo qHi (1022274811/1024000000:ℚ) (9973310427963,9973310427967) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (1023725189/1024000000:ℚ) (9995746768166,9995746768169) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1025725189/1024000000:ℚ) (10026715888073,10026715888076) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw410,![pw415,pw416,pw416,pw417]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw136.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw418 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw409.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt90 pt87 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw128,pw138] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw419 := cornerPower qLo qHi (1022170851/1024000000:ℚ) (9971702953725,9971702953728) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (1023829149/1024000000:ℚ) (9997355671743,9997355671746) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1015829149/1024000000:ℚ) (9873825830123,9873825830126) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (1017829149/1024000000:ℚ) (9904655134533,9904655134537) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw372,pw410,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (25597401/25600000:ℚ) (9998390939366,9998390939369) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (25602599/25600000:ℚ) (10001609156192,10001609156195) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (25402599/25600000:ℚ) (9878059843796,9878059843800) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw372,pw0,![pw423,pw424,pw425,pw425]⟩

private def pw426 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw426.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt89 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw128,pw128] (by decide +kernel) (gx:=gap32Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def pw427 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (2046066891/2048000000:ℚ) (9985043655751,9985043655754) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (2047933109/2048000000:ℚ) (9999482330497,9999482330500) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (2031933109/2048000000:ℚ) (9875942753217,9875942753221) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (2033933109/2048000000:ℚ) (9891354190237,9891354190241) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw372,pw427,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (2046274811/2048000000:ℚ) (9986651923326,9986651923329) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (2047725189/2048000000:ℚ) (9997873300609,9997873300612) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (2049725189/2048000000:ℚ) (10013354655680,10013354655684) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw0,pw427,![pw432,pw433,pw433,pw434]⟩

private def pw435 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw426.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt94 pt91 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw128,pw138] (by decide +kernel) (gx:=gap33Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw436 := cornerPower qLo qHi (2046170851/2048000000:ℚ) (9985847777589,9985847777592) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (2047829149/2048000000:ℚ) (9998677803608,9998677803611) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (2039829149/2048000000:ℚ) (9936839003459,9936839003463) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (2041829149/2048000000:ℚ) (9952285427574,9952285427577) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw393,pw427,![pw436,pw437,pw438,pw439]⟩

private def pw440 := cornerPower qLo qHi (51197401/51200000:ℚ) (9999195457737,9999195457740) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (51202599/51200000:ℚ) (10000804566150,10000804566153) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (51002599/51200000:ℚ) (9938960902303,9938960902306) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw393,pw0,![pw440,pw441,pw442,pw442]⟩

private def pw443 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw443.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw443 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt93 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw128,pw128] (by decide +kernel) (gx:=gap34Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def pw444 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (4094066891/4096000000:ℚ) (9992520795126,9992520795129) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (4095933109/4096000000:ℚ) (9999741164012,9999741164015) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (4079933109/4096000000:ℚ) (9937899931980,9937899931983) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (4081933109/4096000000:ℚ) (9945622341387,9945622341390) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw393,pw444,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (4094274811/4096000000:ℚ) (9993325139142,9993325139145) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (4095725189/4096000000:ℚ) (9998936629436,9998936629439) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (4097725189/4096000000:ℚ) (10006676505607,10006676505610) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw0,pw444,![pw449,pw450,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw443.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw443 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt95 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw128,pw138] (by decide +kernel) (gx:=gap35Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw453 := cornerPower qLo qHi (4094170851/4096000000:ℚ) (9992922964147,9992922964150) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (4095829149/4096000000:ℚ) (9999338893737,9999338893740) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (4087829149/4096000000:ℚ) (9968401039177,9968401039181) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (4089829149/4096000000:ℚ) (9976132185467,9976132185470) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw410,pw444,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (102397401/102400000:ℚ) (9999597725881,9999597725884) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (102402599/102400000:ℚ) (10000402280088,10000402280091) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (102202599/102400000:ℚ) (9969463210101,9969463210105) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw410,pw0,![pw457,pw458,pw459,pw459]⟩

private def pw460 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw460.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw460 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt97 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw128,pw128] (by decide +kernel) (gx:=gap37Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half true false

private def pw461 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (8190066891/8192000000:ℚ) (9996260139400,9996260139403) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (8191933109/8192000000:ℚ) (9999870581696,9999870581699) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (8175933109/8192000000:ℚ) (9968932119418,9968932119422) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (8177933109/8192000000:ℚ) (9972797492043,9972797492046) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw410,pw461,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (8190274811/8192000000:ℚ) (9996662363958,9996662363961) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (8191725189/8192000000:ℚ) (9999468309500,9999468309503) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (8193725189/8192000000:ℚ) (10003338047227,10003338047230) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw0,pw461,![pw466,pw467,pw467,pw468]⟩

private def pw469 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw460.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw460 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt102 pt99 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw128,pw138] (by decide +kernel) (gx:=gap38Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half true true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half false false

private def pw470 := cornerPower qLo qHi (8190170851/8192000000:ℚ) (9996461250933,9996461250936) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (8191829149/8192000000:ℚ) (9999669444852,9999669444855) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (8183829149/8192000000:ℚ) (9984195905864,9984195905867) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (8185829149/8192000000:ℚ) (9988063461477,9988063461480) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw427,pw461,![pw470,pw471,pw472,pw473]⟩

private def pw474 := cornerPower qLo qHi (204797401/204800000:ℚ) (9999798862193,9999798862196) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (204802599/204800000:ℚ) (10000201139297,10000201139300) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (204602599/204800000:ℚ) (9984727296515,9984727296518) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw427,pw0,![pw474,pw475,pw476,pw476]⟩

private def pw477 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (1:ℚ) pw477.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw477 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt101 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw138,pw128,pw128] (by decide +kernel) (gx:=gap39Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111111111111111111111 : RayRectangle := box_11111111111111111111111.half false true

private theorem check_111111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111111 :=
  cornerCheck_split box_11111111111111111111111 false check_111111111111111111111110 check_111111111111111111111111

private theorem check_1111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111 :=
  cornerCheck_split box_1111111111111111111111 true check_11111111111111111111110 check_11111111111111111111111

private theorem check_111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111 :=
  cornerCheck_split box_111111111111111111111 false check_1111111111111111111110 check_1111111111111111111111

private theorem check_11111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111 :=
  cornerCheck_split box_11111111111111111111 true check_111111111111111111110 check_111111111111111111111

private theorem check_1111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111 :=
  cornerCheck_split box_1111111111111111111 false check_11111111111111111110 check_11111111111111111111

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_split box_111111111111111111 true check_1111111111111111110 check_1111111111111111111

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_split box_11111111111111111 false check_111111111111111110 check_111111111111111111

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 true check_11111111111111110 check_11111111111111111

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 false check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 true check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 false check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 true check_1111111111110 check_1111111111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)], ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)], ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)], ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]]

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

end HlawkaHalfThinBandBox00110Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (53/400:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (49/400:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9073443/50000000:ℚ), (39138749/100000000:ℚ), (8542873/20000000:ℚ)], ![(9073443/50000000:ℚ), (37138749/100000000:ℚ), (8942873/20000000:ℚ)], ![(8010943/50000000:ℚ), (41263749/100000000:ℚ), (8542873/20000000:ℚ)], ![(7010943/50000000:ℚ), (41263749/100000000:ℚ), (8942873/20000000:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (151/400:ℚ), (9/20:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)], ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)], ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)], ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 0 HlawkaHalfThinBandBox1111Chart0.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox1111Chart0.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 1 HlawkaHalfThinBandBox00110Chart1.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox00110Chart1.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

