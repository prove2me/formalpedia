-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_on_sorted_interior_band_chart_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T12:48:36.678536+00:00
-- url     : https://prove2.me/submissions/6540fa1e-b50f-4edf-8dc3-5a7525770fc0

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

namespace HlawkaBroadInteriorFirstChart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(2957521/4194304:ℚ), (586353/2097152:ℚ), (-564983/2097152:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)] ![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)],
  cornerProfileOf 1 ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)] ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)],
  cornerProfileOf 1 ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)] ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)],
  cornerProfileOf 1 ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)] ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)],
  cornerProfileOf 1 ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)],
  cornerProfileOf 1 ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)] ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)],
  cornerProfileOf 1 ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)] ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)],
  cornerProfileOf 1 ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]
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

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3539455/8388608:ℚ) (2547004705921,2547004705948) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (13237761/8388608:ℚ) (20607253705186,20607253705289) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (109665/1048576:ℚ) (279186076060,279186076070) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (633953/1048576:ℚ) (4504201126845,4504201126872) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1463199/1048576:ℚ) (16957022377543,16957022377606) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (5842127/16777216:ℚ) (1878672898074,1878672898099) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (19323697/16777216:ℚ) (12510355781796,12510355781818) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (14230735/16777216:ℚ) (7703480120937,7703480120953) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (517857/16777216:ℚ) (40355080868,40355080873) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (8906465/16777216:ℚ) (3665323254490,3665323254518) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16259359/16777216:ℚ) (9515210416398,9515210416404) (by decide +kernel)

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

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw15 := cornerPower qLo qHi (907495/16777216:ℚ) (98186005881,98186005887) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (11675417/16777216:ℚ) (5629264101132,5629264101157) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (21879015/16777216:ℚ) (15232060293939,15232060293985) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw15,pw16,pw17,pw15]⟩

private def pw18 := cornerPower qLo qHi (1072139/8388608:ℚ) (383648050423,383648050434) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (5219317/8388608:ℚ) (4713862502490,4713862502517) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (7363595/8388608:ℚ) (8133755488014,8133755488028) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3122165/8388608:ℚ) (2087757861560,2087757861585) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw18,pw19,pw20,pw21]⟩

private def pw22 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_leaf box_00010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half true true

private def pw24 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1784815/8388608:ℚ) (860502119999,860502120017) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (6603793/8388608:ℚ) (6844284043951,6844284043971) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (10173423/8388608:ℚ) (13576371823813,13576371823844) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw25,pw26,pw27,pw25]⟩

private def pw28 := cornerPower qLo qHi (4806413/16777216:ℚ) (1378877687269,1378877687291) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (11970803/16777216:ℚ) (5856658039521,5856658039545) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (13195021/16777216:ℚ) (6833966764678,6833966764699) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (3582195/16777216:ℚ) (865307822659,865307822676) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw28,pw29,pw30,pw31]⟩

private def gap2Cap : ℚ := pw22.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_leaf box_00011 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw32 := cornerPower qLo qHi (143917/524288:ℚ) (1288577100721,1288577100742) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (380371/524288:ℚ) (6013338240946,6013338240969) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (668205/524288:ℚ) (14687897672687,14687897672728) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw32,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (359463/8388608:ℚ) (67875760208,67875760213) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3834841/8388608:ℚ) (2892036863244,2892036863271) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (4553767/8388608:ℚ) (3797337377872,3797337377900) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (8029145/8388608:ℚ) (9329386025530,9329386025537) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw35,pw36,pw37,pw38]⟩

private def gap3Cap : ℚ := pw13.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw39 := cornerPower qLo qHi (201069/33554432:ℚ) (3003113679,3003113682) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (16576147/33554432:ℚ) (3270238264983,3270238265011) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (25366893/33554432:ℚ) (6418811342770,6418811342792) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (24964755/33554432:ℚ) (6258280451847,6258280451870) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (5525339/33554432:ℚ) (573264040651,573264040665) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (19640485/33554432:ℚ) (4278991204078,4278991204105) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (22302555/33554432:ℚ) (5234017196637,5234017196663) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw44]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def pw46 := cornerPower qLo qHi (10849609/33554432:ℚ) (1670460218121,1670460218144) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (22704823/33554432:ℚ) (5384433332063,5384433332088) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (19238217/33554432:ℚ) (4140918847076,4140918847103) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (14316215/33554432:ℚ) (2592316413189,2592316413216) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw46,pw47,pw48,pw49]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw50 := cornerPower qLo qHi (3381061/16777216:ℚ) (789576232368,789576232385) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (9201851/16777216:ℚ) (3859854493706,3859854493734) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (7575365/16777216:ℚ) (2835871587951,2835871587978) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (13396155/16777216:ℚ) (6999809001073,6999809001093) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw50,pw51,pw52,pw53]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw54 := cornerPower qLo qHi (4093737/16777216:ℚ) (1069182985681,1069182985700) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (10586327/16777216:ℚ) (4820008142072,4820008142099) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (10385193/16777216:ℚ) (4675670224839,4675670224866) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (8489175/16777216:ℚ) (3396892907573,3396892907601) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (12287461/67108864:ℚ) (678233190856,678233190871) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (38044187/67108864:ℚ) (4067430020144,4067430020171) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (37453285/67108864:ℚ) (3967755412209,3967755412237) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (46432795/67108864:ℚ) (5577983522968,5577983522993) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (17611731/67108864:ℚ) (1199974186765,1199974186785) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (41108525/67108864:ℚ) (4598793541766,4598793541793) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (34388947/67108864:ℚ) (3465681821270,3465681821298) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw62,pw63,pw64,pw63]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw67 := cornerPower qLo qHi (22936001/67108864:ℚ) (1823861752030,1823861752054) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (44172863/67108864:ℚ) (5153855448093,5153855448119) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (31324609/67108864:ℚ) (2989131739857,2989131739884) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (35784255/67108864:ℚ) (3691185809338,3691185809366) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw67,pw68,pw69,pw70]⟩

private def gap5Cap : ℚ := pw65.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt12 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (9424257/33554432:ℚ) (1336253295542,1336253295563) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (19935871/33554432:ℚ) (4381438462382,4381438462409) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (13618561/33554432:ℚ) (2394964562205,2394964562231) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (24130175/33554432:ℚ) (5929937810103,5929937810127) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw71,pw72,pw73,pw74]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt13 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw75 := cornerPower qLo qHi (36460245/134217728:ℚ) (1267437633373,1267437633394) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (80980267/134217728:ℚ) (4489630533425,4489630533452) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (61626069/134217728:ℚ) (2912129544421,2912129544449) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (89368875/134217728:ℚ) (5248778308732,5248778308758) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (47108785/134217728:ℚ) (1902413431742,1902413431766) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (87108943/134217728:ℚ) (5039968534739,5039968534765) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (55497393/134217728:ℚ) (2466651310183,2466651310209) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (78720335/134217728:ℚ) (4292673078770,4292673078798) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw65,pw24,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw84.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw85 := cornerPower qLo qHi (41784515/134217728:ℚ) (1573075961149,1573075961172) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (84044605/134217728:ℚ) (4761864751069,4761864751096) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (58561731/134217728:ℚ) (2685980668453,2685980668480) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw85,pw86,pw87,pw86]⟩

private def pw88 := cornerPower qLo qHi (21510649/67108864:ℚ) (1647510637273,1647510637296) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (41403911/67108864:ℚ) (4651278128609,4651278128636) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (25704953/67108864:ℚ) (2184973415966,2184973415992) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (45598215/67108864:ℚ) (5419915327294,5419915327320) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw24,pw65,![pw88,pw89,pw90,pw91]⟩

private def gap7Cap : ℚ := pw83.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw92 := cornerPower qLo qHi (1510799/4194304:ℚ) (1982180876860,1982180876885) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (2683505/4194304:ℚ) (4927023599156,4927023599182) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw24,pw24,![pw92,pw93,pw92,pw93]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw94 := cornerPower qLo qHi (3368561/16777216:ℚ) (784954551453,784954551470) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (5020047/16777216:ℚ) (1477271949272,1477271949294) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (28534385/16777216:ℚ) (23204350385645,23204350385779) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw94,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (1955709/16777216:ℚ) (331566907596,331566907607) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (6432899/16777216:ℚ) (2188563983331,2188563983356) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (23210115/16777216:ℚ) (16726773935425,16726773935486) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw97,pw98,pw97,pw99]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt9 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw100 := cornerPower qLo qHi (2674635/33554432:ℚ) (181527273157,181527273165) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (14102581/33554432:ℚ) (2531272051305,2531272051331) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (11063243/33554432:ℚ) (1722892487475,1722892487498) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (39268405/33554432:ℚ) (12830466005572,12830466005597) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (7998905/33554432:ℚ) (1030417385082,1030417385101) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (17166919/33554432:ℚ) (3456883340633,3456883340661) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (33944135/33554432:ℚ) (10184702701801,10184702701806) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw104,pw105,pw104,pw106]⟩

private def gap9Cap : ℚ := pw22.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw107 := cornerPower qLo qHi (14761027/67108864:ℚ) (907043909155,907043909173) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (35570621/67108864:ℚ) (3656319685749,3656319685777) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (23149635/67108864:ℚ) (1850860498052,1850860498076) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (60736445/67108864:ℚ) (8537343437667,8537343437679) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (20085297/67108864:ℚ) (1477867720996,1477867721018) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (38634959/67108864:ℚ) (4167992159002,4167992159029) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (55412175/67108864:ℚ) (7381952308919,7381952308937) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw111,pw112,pw111,pw113]⟩

private def gap10Cap : ℚ := pw65.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt18 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw114 := cornerPower qLo qHi (38933811/134217728:ℚ) (1406402575813,1406402575835) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (78506701/134217728:ℚ) (4274223550818,4274223550845) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (47322419/134217728:ℚ) (1916105455985,1916105456009) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (103672525/134217728:ℚ) (6641290351619,6641290351641) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (44258081/134217728:ℚ) (1723207759396,1723207759419) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (81571039/134217728:ℚ) (4541653491278,4541653491306) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (98348255/134217728:ℚ) (6108879428030,6108879428053) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw118,pw119,pw118,pw120]⟩

private def gap11Cap : ℚ := pw83.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt22 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def pw121 := cornerPower qLo qHi (49582351/134217728:ℚ) (2063151078976,2063151079001) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (84635377/134217728:ℚ) (4815026248861,4815026248887) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (41193743/134217728:ℚ) (1537970875614,1537970875637) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (93023985/134217728:ℚ) (5593070402224,5593070402249) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw65,pw24,![pw121,pw122,pw123,pw124]⟩

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_leaf box_0101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw125 := cornerPower qLo qHi (2843429/8388608:ℚ) (1800152561240,1800152561264) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (5020891/8388608:ℚ) (4432996866362,4432996866389) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2319141/8388608:ℚ) (1303214745074,1303214745095) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (6593755/8388608:ℚ) (6827802131872,6827802131892) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw125,pw126,pw127,pw128]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw84.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt29 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def pw129 := cornerPower qLo qHi (25409567/67108864:ℚ) (2145311492365,2145311492390) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (41699297/67108864:ℚ) (4703982206843,4703982206870) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (17020959/67108864:ℚ) (1136804806513,1136804806532) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (50087905/67108864:ℚ) (6289776841742,6289776841764) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw129,pw130,pw131,pw132]⟩

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_leaf box_0101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw133 := cornerPower qLo qHi (666315/2097152:ℚ) (1624678440841,1624678440864) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1168693/2097152:ℚ) (3958506098310,3958506098338) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (404171/2097152:ℚ) (735612617340,735612617356) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1955125/2097152:ℚ) (8948069835380,8948069835390) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw133,pw134,pw135,pw136]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt29 pt27 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def pw137 := cornerPower qLo qHi (23984215/67108864:ℚ) (1957728966109,1957728966133) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (38930345/67108864:ℚ) (4218612421481,4218612421509) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (11401303/67108864:ℚ) (602359285432,602359285446) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (59901865/67108864:ℚ) (8352157476521,8352157476534) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw65,![pw137,pw138,pw139,pw140]⟩

private theorem check_010101110 : CornerCheck form profiles criticalQ box_010101110 :=
  cornerCheck_leaf box_010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_010101111 : RayRectangle := box_01010111.half true true

private def pw141 := cornerPower qLo qHi (13323175/33554432:ℚ) (2313154921312,2313154921338) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (20231257/33554432:ℚ) (4484777541876,4484777541903) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (4934567/33554432:ℚ) (479200634414,479200634427) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (28619865/33554432:ℚ) (7771540740102,7771540740118) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw141,pw142,pw143,pw144]⟩

private theorem check_010101111 : CornerCheck form profiles criticalQ box_010101111 :=
  cornerCheck_leaf box_010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_01010111 : CornerCheck form profiles criticalQ box_01010111 :=
  cornerCheck_split box_01010111 true check_010101110 check_010101111

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw145 := cornerPower qLo qHi (1154461/4194304:ℚ) (1294124914088,1294124914109) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1991267/4194304:ℚ) (3070551849745,3070551849772) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (105885/4194304:ℚ) (29343138086,29343138091) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (5136995/4194304:ℚ) (13789697556521,13789697556554) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw145,pw146,pw147,pw148]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw23.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt25 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def pw149 := cornerPower qLo qHi (11897823/33554432:ℚ) (1933389254742,1933389254767) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (17462305/33554432:ℚ) (3551632700465,3551632700492) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (685089/33554432:ℚ) (20960844774,20960844778) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (38433825/33554432:ℚ) (12400959237159,12400959237180) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw149,pw150,pw151,pw152]⟩

private theorem check_0101110 : CornerCheck form profiles criticalQ box_0101110 :=
  cornerCheck_leaf box_0101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt35 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half true true

private def pw153 := cornerPower qLo qHi (7279979/16777216:ℚ) (2662617685699,2662617685725) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (9497237/16777216:ℚ) (4058073549236,4058073549263) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1108629/16777216:ℚ) (134849516571,134849516578) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (17885845/16777216:ℚ) (11067395280928,11067395280938) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw153,pw154,pw155,pw156]⟩

private theorem check_0101111 : CornerCheck form profiles criticalQ box_0101111 :=
  cornerCheck_leaf box_0101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_010111 : CornerCheck form profiles criticalQ box_010111 :=
  cornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw157 := cornerPower qLo qHi (1065889/8388608:ℚ) (380109387445,380109387456) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (17843105/8388608:ℚ) (33076522970322,33076522970591) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw157,pw157,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (798123/4194304:ℚ) (720927757938,720927757954) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1299029/4194304:ℚ) (1560231391718,1560231391740) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (7590485/4194304:ℚ) (25603632816119,25603632816284) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw159,pw160,pw160,pw161]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt25 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw162 := cornerPower qLo qHi (5854627/16777216:ℚ) (1885047907014,1885047907038) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (6728285/16777216:ℚ) (2349969828356,2349969828382) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (27699805/16777216:ℚ) (22137898266273,22137898266394) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw162,pw163,pw163,pw164]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt38 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half false false

private def pw165 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (10472471/33554432:ℚ) (1579367925684,1579367925707) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (14693353/33554432:ℚ) (2701385200896,2701385200923) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (6304745/33554432:ℚ) (706621224366,706621224382) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (48247785/33554432:ℚ) (17782472867818,17782472867890) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw165,pw13,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (15796741/33554432:ℚ) (3029899159382,3029899159409) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (17757691/33554432:ℚ) (3647324292238,3647324292266) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (9369083/33554432:ℚ) (1323875302432,1323875302453) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (42923515/33554432:ℚ) (14774215476135,14774215476177) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw165,pw24,![pw170,pw171,pw172,pw173]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt40 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half false true

private def pw174 := cornerPower qLo qHi (4258381/8388608:ℚ) (3414405572429,3414405572457) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (4130227/8388608:ℚ) (3252982393109,3252982393136) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (12518835/8388608:ℚ) (18861828591100,18861828591184) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw174,pw175,pw175,pw176]⟩

private def pw177 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw177.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw177 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 false check_011110 check_011111

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw178 := cornerPower qLo qHi (6231765/16777216:ℚ) (2081103291216,2081103291241) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (14739755/16777216:ℚ) (8144757219853,8144757219867) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (18814677/16777216:ℚ) (11992078811769,11992078811786) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw178,pw179,pw180,pw178]⟩

private def pw181 := cornerPower qLo qHi (1867137/4194304:ℚ) (2772754923488,2772754923515) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (3375743/4194304:ℚ) (7088478845640,7088478845660) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2915713/4194304:ℚ) (5619665145929,5619665145954) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (230015/4194304:ℚ) (100349415132,100349415138) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw181,pw182,pw183,pw184]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt47 pt7 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw185 := cornerPower qLo qHi (2223475/4194304:ℚ) (3657130892602,3657130892629) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (4067981/4194304:ℚ) (9526867625878,9526867625884) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (4320627/4194304:ℚ) (10481542671547,10481542671553) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw185,pw186,pw187,pw185]⟩

private def pw188 := cornerPower qLo qHi (10130683/16777216:ℚ) (4495360871500,4495360871528) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (15035141/16777216:ℚ) (8404969585861,8404969585874) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1742075/16777216:ℚ) (276023975035,276023975044) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw188,pw189,pw188,pw190]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt49 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def pw191 := cornerPower qLo qHi (7109085/8388608:ℚ) (7692702350319,7692702350336) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (9668131/8388608:ℚ) (12523251439772,12523251439794) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw191,pw192,pw191,pw191]⟩

private def pw193 := cornerPower qLo qHi (15454953/16777216:ℚ) (8779961032604,8779961032615) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (18099479/16777216:ℚ) (11277645952571,11277645952583) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (7066345/16777216:ℚ) (2539842954179,2539842954205) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw193,pw194,pw195,pw195]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt51 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def box_1010000 : RayRectangle := box_101000.half true false

private def pw196 := cornerPower qLo qHi (12274961/33554432:ℚ) (2031419844113,2031419844137) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (25473775/33554432:ℚ) (6461729934326,6461729934348) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (24857873/33554432:ℚ) (6215866690638,6215866690661) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (4502255/33554432:ℚ) (414386715573,414386715585) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (211121/524288:ℚ) (2365259620469,2365259620494) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (378703/524288:ℚ) (5971596980827,5971596980851) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (276657/524288:ℚ) (3630526638518,3630526638546) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (182095/524288:ℚ) (1870989138159,1870989138183) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw200,pw201,pw202,pw203]⟩

private theorem check_1010000 : CornerCheck form profiles criticalQ box_1010000 :=
  cornerCheck_leaf box_1010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt53 pt12 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1010001 : RayRectangle := box_101000.half true true

private def pw204 := cornerPower qLo qHi (16173879/33554432:ℚ) (3145348686705,3145348686732) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (25769161/33554432:ℚ) (6580890477871,6580890477892) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (8991945/33554432:ℚ) (1240411802291,1240411802312) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw204,pw205,pw204,pw206]⟩

private theorem check_1010001 : CornerCheck form profiles criticalQ box_1010001 :=
  cornerCheck_leaf box_1010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt48 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_split box_101000 true check_1010000 check_1010001

private def box_101001 : RayRectangle := box_10100.half true true

private def pw207 := cornerPower qLo qHi (21498149/33554432:ℚ) (4937980447460,4937980447486) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (28833499/33554432:ℚ) (7863686439441,7863686439457) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (13109541/33554432:ℚ) (2254643558877,2254643558902) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (3667675/33554432:ℚ) (299420796571,299420796581) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw207,pw208,pw209,pw210]⟩

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_leaf box_101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt50 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half true false

private def box_10101000 : RayRectangle := box_1010100.half false false

private def box_101010000 : RayRectangle := box_10101000.half true false

private def pw211 := cornerPower qLo qHi (24361353/67108864:ℚ) (2006744622896,2006744622921) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (46941815/67108864:ℚ) (5675212206356,5675212206380) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (36944265/67108864:ℚ) (3882626760136,3882626760164) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (25970295/67108864:ℚ) (2220829404918,2220829404943) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw65,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (3199767/8388608:ℚ) (2170599991814,2170599991840) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (5713129/8388608:ℚ) (5440052634238,5440052634263) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3724055/8388608:ℚ) (2760738234527,2760738234554) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (4140265/8388608:ℚ) (3265521958204,3265521958231) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw215,pw216,pw217,pw218]⟩

private theorem check_101010000 : CornerCheck form profiles criticalQ box_101010000 :=
  cornerCheck_leaf box_101010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt57 pt17 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_101010001 : RayRectangle := box_10101000.half true true

private def pw219 := cornerPower qLo qHi (28260271/67108864:ℚ) (2539115368791,2539115368817) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (47237201/67108864:ℚ) (5731918205117,5731918205142) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (30459985/67108864:ℚ) (2859422260079,2859422260106) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw219,pw220,pw219,pw221]⟩

private theorem check_101010001 : CornerCheck form profiles criticalQ box_101010001 :=
  cornerCheck_leaf box_101010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt54 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_10101000 : CornerCheck form profiles criticalQ box_10101000 :=
  cornerCheck_split box_10101000 true check_101010000 check_101010001

private def box_10101001 : RayRectangle := box_1010100.half false true

private def box_101010010 : RayRectangle := box_10101001.half true false

private def box_1010100100 : RayRectangle := box_101010010.half false false

private def pw222 := cornerPower qLo qHi (52433055/134217728:ℚ) (2254295403638,2254295403664) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (90173281/134217728:ℚ) (5323855262583,5323855262609) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (73396065/134217728:ℚ) (3841691763053,3841691763080) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw222,pw223,pw222,pw224]⟩

private theorem check_1010100100 : CornerCheck form profiles criticalQ box_1010100100 :=
  cornerCheck_leaf box_1010100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt58 pt20 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1010100101 : RayRectangle := box_101010010.half false true

private def pw225 := cornerPower qLo qHi (26834919/67108864:ℚ) (2339153726145,2339153726171) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (44468249/67108864:ℚ) (5208586447840,5208586447865) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (22640615/67108864:ℚ) (1786773087416,1786773087440) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (40273945/67108864:ℚ) (4451696088923,4451696088950) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw24,pw65,![pw225,pw226,pw227,pw228]⟩

private theorem check_1010100101 : CornerCheck form profiles criticalQ box_1010100101 :=
  cornerCheck_leaf box_1010100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt60 pt23 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_101010010 : CornerCheck form profiles criticalQ box_101010010 :=
  cornerCheck_split box_101010010 false check_1010100100 check_1010100101

private def box_101010011 : RayRectangle := box_10101001.half true true

private def box_1010100110 : RayRectangle := box_101010011.half false false

private def pw229 := cornerPower qLo qHi (57757325/134217728:ℚ) (2627739293636,2627739293663) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (93237619/134217728:ℚ) (5613442522589,5613442522614) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (49368717/134217728:ℚ) (2049079419821,2049079419846) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (68071795/134217728:ℚ) (3409458498061,3409458498089) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw229,pw230,pw231,pw232]⟩

private theorem check_1010100110 : CornerCheck form profiles criticalQ box_1010100110 :=
  cornerCheck_leaf box_1010100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1010100111 : RayRectangle := box_101010011.half false true

private def pw233 := cornerPower qLo qHi (14748527/33554432:ℚ) (2717480369570,2717480369597) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (23000209/33554432:ℚ) (5495882606458,5495882606483) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (10554223/33554432:ℚ) (1598953707768,1598953707790) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (18805905/33554432:ℚ) (3994406118468,3994406118495) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw233,pw234,pw235,pw236]⟩

private theorem check_1010100111 : CornerCheck form profiles criticalQ box_1010100111 :=
  cornerCheck_leaf box_1010100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_101010011 : CornerCheck form profiles criticalQ box_101010011 :=
  cornerCheck_split box_101010011 false check_1010100110 check_1010100111

private theorem check_10101001 : CornerCheck form profiles criticalQ box_10101001 :=
  cornerCheck_split box_10101001 true check_101010010 check_101010011

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_split box_1010100 false check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half true true

private def box_10101010 : RayRectangle := box_1010101.half false false

private def pw237 := cornerPower qLo qHi (33584541/67108864:ℚ) (3338075295968,3338075295996) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (50301539/67108864:ℚ) (6332349704368,6332349704390) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (25195933/67108864:ℚ) (2116793960653,2116793960678) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (25135715/67108864:ℚ) (2108781061599,2108781061624) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw237,pw238,pw239,pw240]⟩

private theorem check_10101010 : CornerCheck form profiles criticalQ box_10101010 :=
  cornerCheck_leaf box_10101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt59 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10101011 : RayRectangle := box_1010101.half false true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def pw241 := cornerPower qLo qHi (68405865/134217728:ℚ) (3436016609258,3436016609286) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (99366295/134217728:ℚ) (6209408051273,6209408051296) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (43240041/134217728:ℚ) (1660807304286,1660807304309) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (57423255/134217728:ℚ) (2603690363753,2603690363780) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw241,pw242,pw243,pw244]⟩

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_leaf box_101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt64 pt62 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_101010111 : RayRectangle := box_10101011.half false true

private def pw245 := cornerPower qLo qHi (8705331/16777216:ℚ) (3534999303326,3534999303354) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (12266189/16777216:ℚ) (6087358284148,6087358284171) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (4511027/16777216:ℚ) (1247001302794,1247001302815) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (8071885/16777216:ℚ) (3136073271878,3136073271905) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw245,pw246,pw247,pw248]⟩

private theorem check_101010111 : CornerCheck form profiles criticalQ box_101010111 :=
  cornerCheck_leaf box_101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt65 pt63 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_10101011 : CornerCheck form profiles criticalQ box_10101011 :=
  cornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : CornerCheck form profiles criticalQ box_1010101 :=
  cornerCheck_split box_1010101 false check_10101010 check_10101011

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_split box_101010 true check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def pw249 := cornerPower qLo qHi (44233081/67108864:ℚ) (5164995702253,5164995702279) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (56430215/67108864:ℚ) (7598060608385,7598060608402) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (19067257/67108864:ℚ) (1360915626711,1360915626732) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (14487175/67108864:ℚ) (880517557095,880517557112) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw249,pw250,pw251,pw252]⟩

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_leaf box_1010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt64 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1010111 : RayRectangle := box_101011.half false true

private def box_10101110 : RayRectangle := box_1010111.half true false

private def box_101011100 : RayRectangle := box_10101110.half false false

private def pw253 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (38908811/67108864:ℚ) (4214914524551,4214914524578) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (53365877/67108864:ℚ) (6954573432451,6954573432471) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (22131595/67108864:ℚ) (1723523052606,1723523052630) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (19811445/67108864:ℚ) (1446058460915,1446058460937) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw22,pw253,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (79054405/134217728:ℚ) (4321582257534,4321582257561) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (105494971/134217728:ℚ) (6827278076858,6827278076878) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (37111365/134217728:ℚ) (1303499152696,1303499152717) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (46774715/134217728:ℚ) (1881075276655,1881075276679) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw65,pw253,![pw258,pw259,pw260,pw261]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw23.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101011100 : CornerCheck form profiles criticalQ box_101011100 :=
  cornerCheck_leaf box_101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt68 pt65 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_101011101 : RayRectangle := box_10101110.half false true

private def pw262 := cornerPower qLo qHi (20072797/33554432:ℚ) (4429230676278,4429230676305) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (26064547/33554432:ℚ) (6700852724827,6700852724848) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (7489885/33554432:ℚ) (928440242254,928440242272) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (13481635/33554432:ℚ) (2356911292539,2356911292565) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw24,pw253,![pw262,pw263,pw264,pw265]⟩

private theorem check_101011101 : CornerCheck form profiles criticalQ box_101011101 :=
  cornerCheck_leaf box_101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_10101110 : CornerCheck form profiles criticalQ box_10101110 :=
  cornerCheck_split box_10101110 false check_101011100 check_101011101

private def box_10101111 : RayRectangle := box_1010111.half true true

private def box_101011110 : RayRectangle := box_10101111.half false false

private def pw266 := cornerPower qLo qHi (89702945/134217728:ℚ) (5279910000954,5279910000980) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (111623647/134217728:ℚ) (7466514741614,7466514741632) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (30982689/134217728:ℚ) (979194570334,979194570352) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (36126175/134217728:ℚ) (1249080850156,1249080850176) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw270.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw270 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101011110 : CornerCheck form profiles criticalQ box_101011110 :=
  cornerCheck_leaf box_101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt67 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_101011111 : RayRectangle := box_10101111.half false true

private def pw271 := cornerPower qLo qHi (5683733/8388608:ℚ) (5395754874246,5395754874271) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (6899179/8388608:ℚ) (7335818724597,7335818724615) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (1489429/8388608:ℚ) (645975503981,645975503996) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (2704875/8388608:ℚ) (1663118721721,1663118721744) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw271,pw272,pw273,pw274]⟩

private theorem check_101011111 : CornerCheck form profiles criticalQ box_101011111 :=
  cornerCheck_leaf box_101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt71 pt70 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10101111 : CornerCheck form profiles criticalQ box_10101111 :=
  cornerCheck_split box_10101111 false check_101011110 check_101011111

private theorem check_1010111 : CornerCheck form profiles criticalQ box_1010111 :=
  cornerCheck_split box_1010111 true check_10101110 check_10101111

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw275 := cornerPower qLo qHi (6396409/8388608:ℚ) (6506760797694,6506760797716) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (8283655/8388608:ℚ) (9802426347675,9802426347679) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (4299257/8388608:ℚ) (3466497921641,3466497921669) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (2202105/8388608:ℚ) (1200525961232,1200525961252) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw3,pw165,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (26822419/33554432:ℚ) (7012280942294,7012280942314) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (31897837/33554432:ℚ) (9228875833351,9228875833359) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (10045203/33554432:ℚ) (1478463581374,1478463581396) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1656595/33554432:ℚ) (84955856883,84955856888) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw165,![pw279,pw280,pw281,pw282]⟩

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_leaf box_101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt73 pt56 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw283 := cornerPower qLo qHi (32146689/33554432:ℚ) (9343252247415,9343252247422) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (34962175/33554432:ℚ) (10673068175760,10673068175768) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (6980865/33554432:ℚ) (830439761174,830439761191) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw283,pw284,pw285,pw285]⟩

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_leaf box_101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt52 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw286 := cornerPower qLo qHi (54881621/67108864:ℚ) (7270241527262,7270241527281) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (62558891/67108864:ℚ) (8946911726534,8946911726544) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (12938581/67108864:ℚ) (736073233434,736073233450) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (3838635/67108864:ℚ) (107280486229,107280486235) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw22,pw165,![pw286,pw287,pw288,pw289]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt74 pt67 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def box_101110100 : RayRectangle := box_10111010.half false false

private def pw290 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (49557351/67108864:ℚ) (6184507624094,6184507624117) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (59494553/67108864:ℚ) (8262323807367,8262323807381) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (16002919/67108864:ℚ) (1030938997712,1030938997731) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (9162905/67108864:ℚ) (425999316700,425999316712) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw22,pw290,![pw291,pw292,pw293,pw294]⟩

private def pw295 := cornerPower qLo qHi (100351485/134217728:ℚ) (6307268217640,6307268217663) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (117752323/134217728:ℚ) (8126622729222,8126622729237) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (24854013/134217728:ℚ) (690481880790,690481880806) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (25477635/134217728:ℚ) (718142432905,718142432921) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw65,pw290,![pw295,pw296,pw297,pw298]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110100 : CornerCheck form profiles criticalQ box_101110100 :=
  cornerCheck_leaf box_101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt77 pt71 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_101110101 : RayRectangle := box_10111010.half false true

private def pw299 := cornerPower qLo qHi (25397067/33554432:ℚ) (6430917052467,6430917052490) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (29128885/33554432:ℚ) (7991752854855,7991752854870) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (4425547/33554432:ℚ) (403252473978,403252473990) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (8157365/33554432:ℚ) (1062957835711,1062957835730) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw24,pw290,![pw299,pw300,pw301,pw302]⟩

private theorem check_101110101 : CornerCheck form profiles criticalQ box_101110101 :=
  cornerCheck_leaf box_101110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt78 pt72 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_split box_10111010 false check_101110100 check_101110101

private def box_10111011 : RayRectangle := box_1011101.half true true

private def pw303 := cornerPower qLo qHi (14029601/16777216:ℚ) (7531625371603,7531625371620) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15330527/16777216:ℚ) (8668189801866,8668189801878) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1446689/16777216:ℚ) (205614404497,205614404505) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2747615/16777216:ℚ) (568320730747,568320730761) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw24,pw165,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw307.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw307 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_leaf box_10111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt76 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw308 := cornerPower qLo qHi (65530161/67108864:ℚ) (9629719208971,9629719208977) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (68687567/67108864:ℚ) (10375411765755,10375411765761) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (6809905/67108864:ℚ) (266145856425,266145856434) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw308,pw309,pw310,pw310]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt75 pt76 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def pw311 := cornerPower qLo qHi (2086467/2097152:ℚ) (9919366504715,9919366504719) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (2107837/2097152:ℚ) (10080874173509,10080874173512) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (10685/2097152:ℚ) (2322256563,2322256566) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw311,pw312,pw313,pw313]⟩

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_leaf box_1011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt81 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def pw314 := cornerPower qLo qHi (97927919/268435456:ℚ) (2022516427912,2022516427937) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (170507537/268435456:ℚ) (4870906120914,4870906120940) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (89539311/268435456:ℚ) (1754884200413,1754884200437) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (178896145/268435456:ℚ) (5256152509218,5256152509244) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw83,pw24,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (108576459/268435456:ℚ) (2382015464731,2382015464757) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (176636213/268435456:ℚ) (5151301913306,5151301913332) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (83410635/268435456:ℚ) (1568352896325,1568352896348) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (168247605/268435456:ℚ) (4768978808142,4768978808169) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw83,pw65,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap22Cap : ℚ := pw322.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw322 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt61 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def pw323 := cornerPower qLo qHi (54906621/134217728:ℚ) (2425163759655,2425163759681) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (87699715/134217728:ℚ) (5094251527924,5094251527950) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (38129405/134217728:ℚ) (1360626657973,1360626657994) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw323,pw324,pw325,pw324]⟩

private def pw326 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw326.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw326 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt84 pt32 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw327 := cornerPower qLo qHi (14035851/33554432:ℚ) (2512314663932,2512314663958) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (21615733/33554432:ℚ) (4980855946848,4980855946875) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (7744395/33554432:ℚ) (978938662349,978938662368) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (23712885/33554432:ℚ) (5768226981512,5768226981537) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw327,pw328,pw329,pw330]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt85 pt34 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw331 := cornerPower qLo qHi (60230891/134217728:ℚ) (2808328814889,2808328814916) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (90764053/134217728:ℚ) (5379243546435,5379243546461) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (35065067/134217728:ℚ) (1191432800006,1191432800026) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (82375445/134217728:ℚ) (4612843889225,4612843889252) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw331,pw332,pw333,pw334]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt63 pt85 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw335 := cornerPower qLo qHi (30733837/67108864:ℚ) (2900275133892,2900275133919) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (44763635/67108864:ℚ) (5263530529991,5263530530017) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (13956621/67108864:ℚ) (829958171343,829958171360) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw335,pw336,pw337,pw336]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt87 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw338 := cornerPower qLo qHi (29308485/67108864:ℚ) (2689997406966,2689997406993) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (41994683/67108864:ℚ) (4756905129813,4756905129839) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (8336965/67108864:ℚ) (366762977672,366762977683) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (54577595/67108864:ℚ) (7206511097289,7206511097308) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw13,pw65,![pw338,pw339,pw340,pw341]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt86 pt37 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw342 := cornerPower qLo qHi (7992655/16777216:ℚ) (3087424757212,3087424757240) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (10881713/16777216:ℚ) (5034903886163,5034903886190) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1701199/16777216:ℚ) (265829455144,265829455153) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (12978865/16777216:ℚ) (6657379877168,6657379877189) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw342,pw343,pw344,pw345]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw346 := cornerPower qLo qHi (70879431/134217728:ℚ) (3635015661694,3635015661722) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (96892729/134217728:ℚ) (5966205051497,5966205051520) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (28936391/134217728:ℚ) (878689913121,878689913139) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (71726905/134217728:ℚ) (3704142238989,3704142239017) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw346,pw347,pw348,pw349]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt66 pt87 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw350 := cornerPower qLo qHi (36058107/67108864:ℚ) (3736058159419,3736058159447) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (47827973/67108864:ℚ) (5845953085482,5845953085507) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (10892283/67108864:ℚ) (560295291818,560295291832) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (39439365/67108864:ℚ) (4306371066744,4306371066772) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw350,pw351,pw352,pw353]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt91 pt88 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw354 := cornerPower qLo qHi (18647445/33554432:ℚ) (3941192383476,3941192383503) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (23295595/33554432:ℚ) (5608172316030,5608172316055) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (1870229/33554432:ℚ) (102964301532,102964301538) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw354,pw355,pw356,pw355]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt92 pt90 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def box_110001000 : RayRectangle := box_11000100.half false false

private def pw357 := cornerPower qLo qHi (81527971/134217728:ℚ) (4537853482304,4537853482331) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (103021405/134217728:ℚ) (6575301645162,6575301645183) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (22807715/134217728:ℚ) (602573206953,602573206968) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (61078365/134217728:ℚ) (2871214847239,2871214847266) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw65,pw253,![pw357,pw358,pw359,pw360]⟩

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_leaf box_110001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt70 pt91 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_110001001 : RayRectangle := box_11000100.half false true

private def pw361 := cornerPower qLo qHi (41382377/67108864:ℚ) (4647444512958,4647444512985) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (50892311/67108864:ℚ) (6450629178931,6450629178953) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (7827945/67108864:ℚ) (331910184662,331910184672) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (34115095/67108864:ℚ) (3422041203713,3422041203741) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw22,pw253,![pw361,pw362,pw363,pw364]⟩

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_leaf box_110001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt94 pt92 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 false check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half true true

private def box_110001010 : RayRectangle := box_11000101.half false false

private def pw365 := cornerPower qLo qHi (92176511/134217728:ℚ) (5512525048201,5512525048226) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (109150081/134217728:ℚ) (7205976496471,7205976496490) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (16679039/134217728:ℚ) (366941109419,366941109431) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (50429825/134217728:ℚ) (2119321788912,2119321788937) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw365,pw366,pw367,pw368]⟩

private theorem check_110001010 : CornerCheck form profiles criticalQ box_110001010 :=
  cornerCheck_leaf box_110001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt72 pt94 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110001011 : RayRectangle := box_11000101.half false true

private def pw369 := cornerPower qLo qHi (46706647/67108864:ℚ) (5630215349429,5630215349453) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (53956649/67108864:ℚ) (7076992059331,7076992059350) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (4763607/67108864:ℚ) (151051624489,151051624497) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (28790825/67108864:ℚ) (2615082681554,2615082681581) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw369,pw370,pw371,pw372]⟩

private theorem check_110001011 : CornerCheck form profiles criticalQ box_110001011 :=
  cornerCheck_leaf box_110001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt96 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_split box_11000101 false check_110001010 check_110001011

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw373 := cornerPower qLo qHi (23971715/33554432:ℚ) (5868336123605,5868336123629) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (26359933/33554432:ℚ) (6821612891642,6821612891663) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (1194109/33554432:ℚ) (50565632300,50565632305) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (17971325/33554432:ℚ) (3717115416277,3717115416304) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw373,pw374,pw375,pw376]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt97 pt93 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw377 := cornerPower qLo qHi (17222093/33554432:ℚ) (3474509338093,3474509338121) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (20526643/33554432:ℚ) (4589003014816,4589003014843) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (3749427/33554432:ℚ) (310067668352,310067668362) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (33109555/33554432:ℚ) (9790676230823,9790676230828) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw377,pw378,pw379,pw380]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt90 pt40 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw381 := cornerPower qLo qHi (4971057/8388608:ℚ) (4363462892583,4363462892610) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (5514703/8388608:ℚ) (5143644111700,5143644111726) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (1320399/8388608:ℚ) (533702626888,533702626902) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (7611855/8388608:ℚ) (8572658897251,8572658897262) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw381,pw382,pw383,pw384]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt93 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def pw385 := cornerPower qLo qHi (12604249/16777216:ℚ) (6355402003350,6355402003373) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (12561575/16777216:ℚ) (6321331549240,6321331549262) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (4172967/16777216:ℚ) (1102165648313,1102165648332) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw385,pw386,pw387,pw386]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt98 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def box_11010000 : RayRectangle := box_1101000.half true false

private def box_110100000 : RayRectangle := box_11010000.half false false

private def pw388 := cornerPower qLo qHi (102825051/134217728:ℚ) (6555449624173,6555449624195) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (115278757/134217728:ℚ) (7857717834939,7857717834955) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (10550363/134217728:ℚ) (177558549234,177558549242) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (39781285/134217728:ℚ) (1455231375881,1455231375903) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw65,pw290,![pw388,pw389,pw390,pw391]⟩

private theorem check_110100000 : CornerCheck form profiles criticalQ box_110100000 :=
  cornerCheck_leaf box_110100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt79 pt96 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110100001 : RayRectangle := box_11010000.half false true

private def pw392 := cornerPower qLo qHi (52030917/67108864:ℚ) (6680861505296,6680861505317) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (57020987/67108864:ℚ) (7724521375401,7724521375417) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (1699269/67108864:ℚ) (29483513082,29483513087) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (23466555/67108864:ℚ) (1891181414418,1891181414442) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw22,pw290,![pw392,pw393,pw394,pw395]⟩

private theorem check_110100001 : CornerCheck form profiles criticalQ box_110100001 :=
  cornerCheck_leaf box_110100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt102 pt97 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11010000 : CornerCheck form profiles criticalQ box_11010000 :=
  cornerCheck_split box_11010000 false check_110100000 check_110100001

private def box_11010001 : RayRectangle := box_1101000.half true true

private def pw396 := cornerPower qLo qHi (57355187/67108864:ℚ) (7796400955092,7796400955108) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (60085325/67108864:ℚ) (8392737042944,8392737042957) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1365069/67108864:ℚ) (20837104079,20837104083) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (18142285/67108864:ℚ) (1257772160675,1257772160695) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw22,pw165,![pw396,pw397,pw398,pw399]⟩

private theorem check_11010001 : CornerCheck form profiles criticalQ box_11010001 :=
  cornerCheck_leaf box_11010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt80 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_split box_1101000 true check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw400 := cornerPower qLo qHi (29295985/33554432:ℚ) (8064537725637,8064537725652) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (29424271/33554432:ℚ) (8120581214775,8120581214789) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (4258447/33554432:ℚ) (379387716443,379387716454) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (12647055/33554432:ℚ) (2129881900615,2129881900640) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw13,pw165,![pw400,pw401,pw402,pw403]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt104 pt98 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw404 := cornerPower qLo qHi (68003727/67108864:ℚ) (10212169548097,10212169548101) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (66214001/67108864:ℚ) (9789479009500,9789479009504) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (7493745/67108864:ℚ) (309732911156,309732911166) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw404,pw405,pw406,pw406]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt82 pt104 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw407 := cornerPower qLo qHi (34620255/33554432:ℚ) (10508104388805,10508104388811) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (32488609/33554432:ℚ) (9501250504976,9501250504982) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (7322785/33554432:ℚ) (895824881033,895824881051) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw407,pw408,pw409,pw409]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt106 pt105 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def pw410 := cornerPower qLo qHi (954149/1048576:ℚ) (8610777165643,8610777165655) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (880859/1048576:ℚ) (7586275557237,7586275557254) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (356571/1048576:ℚ) (1809331500201,1809331500225) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (618715/1048576:ℚ) (4333815328825,4333815328853) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw3,pw165,![pw410,pw411,pw412,pw413]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt105 pt101 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half true true

private def pw414 := cornerPower qLo qHi (17928519/16777216:ℚ) (11109276678228,11109276678239) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (15625913/16777216:ℚ) (8934393675375,8934393675384) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (7237305/16777216:ℚ) (2637922335005,2637922335031) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw414,pw415,pw416,pw416]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def pw417 := cornerPower qLo qHi (4614719/8388608:ℚ) (3878211408466,3878211408494) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (4822465/8388608:ℚ) (4158550907871,4158550907899) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (2725313/8388608:ℚ) (1683080129447,1683080129470) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (10065345/8388608:ℚ) (13348484914860,13348484914889) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw165,pw22,![pw417,pw418,pw419,pw420]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt99 pt45 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw421 := cornerPower qLo qHi (21121011/33554432:ℚ) (4801387575800,4801387575827) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (20822029/33554432:ℚ) (4694109564463,4694109564489) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (12433421/33554432:ℚ) (2073140582546,2073140582571) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (37599245/33554432:ℚ) (11976873988575,11976873988592) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw165,pw13,![pw421,pw422,pw423,pw424]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt100 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def pw425 := cornerPower qLo qHi (34255617/67108864:ℚ) (3444409070411,3444409070439) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (37047551/67108864:ℚ) (3899845204118,3899845204146) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (20270335/67108864:ℚ) (1499505086413,1499505086435) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (83184895/67108864:ℚ) (14054677045729,14054677045765) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw165,pw65,![pw425,pw426,pw427,pw428]⟩

private def pw429 := cornerPower qLo qHi (36729183/67108864:ℚ) (3846861536888,3846861536916) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (34573985/67108864:ℚ) (3495284578341,3495284578369) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (97488545/67108864:ℚ) (18073373983354,18073373983429) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw0,pw65,![pw429,pw430,pw430,pw431]⟩

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_leaf box_11100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt112 pt46 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11100101 : RayRectangle := box_1110010.half true true

private def pw432 := cornerPower qLo qHi (19695659/33554432:ℚ) (4298058942941,4298058942968) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (18053077/33554432:ℚ) (3743951578573,3743951578600) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (47413205/33554432:ℚ) (17297414917035,17297414917102) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw432,pw433,pw433,pw434]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt110 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw435 := cornerPower qLo qHi (11178897/16777216:ℚ) (5254578929606,5254578929632) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (9792623/16777216:ℚ) (4259932364882,4259932364909) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (22375535/16777216:ℚ) (15783567033889,15783567033941) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw435,pw436,pw436,pw437]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt111 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def pw438 := cornerPower qLo qHi (26445281/33554432:ℚ) (6856653045496,6856653045516) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (23886367/33554432:ℚ) (5835255361307,5835255361331) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (15497759/33554432:ℚ) (2939511837537,2939511837564) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (32274975/33554432:ℚ) (9402417457312,9402417457319) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw165,pw3,![pw438,pw439,pw440,pw441]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt101 pt111 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw442 := cornerPower qLo qHi (11891573/16777216:ℚ) (5795339341071,5795339341096) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (11177099/16777216:ℚ) (5253239477427,5253239477453) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (6982795/16777216:ℚ) (2492411054555,2492411054582) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (17468555/16777216:ℚ) (10660943044238,10660943044246) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw165,pw253,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower qLo qHi (25019929/33554432:ℚ) (6280216668614,6280216668637) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (21117415/33554432:ℚ) (4800091981262,4800091981289) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (42088935/33554432:ℚ) (14321513307033,14321513307071) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw0,pw253,![pw446,pw447,pw447,pw448]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt117 pt115 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw449 := cornerPower qLo qHi (1730129/2097152:ℚ) (7371809899476,7371809899494) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (1415599/2097152:ℚ) (5363685275084,5363685275110) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (2464175/2097152:ℚ) (12912590253933,12912590253958) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw449,pw450,pw450,pw451]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt116 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw452 := cornerPower qLo qHi (31769551/33554432:ℚ) (9170116835515,9170116835524) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (26950705/33554432:ℚ) (7065512149995,7065512150015) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (18562097/33554432:ℚ) (3912640253872,3912640253900) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw165,pw165,![pw452,pw453,pw454,pw453]⟩

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_leaf box_111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt108 pt116 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw455 := cornerPower qLo qHi (16503167/16777216:ℚ) (9742342530452,9742342530457) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (12856961/16777216:ℚ) (6558545664597,6558545664619) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (17051265/16777216:ℚ) (10260131296633,10260131296638) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw0,pw165,![pw455,pw456,pw456,pw457]⟩

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_leaf box_111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt120 pt119 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw458 := cornerPower qLo qHi (37093821/33554432:ℚ) (11722703487136,11722703487151) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (30015043/33554432:ℚ) (8380511076688,8380511076700) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (21626435/33554432:ℚ) (4984765083325,4984765083352) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw165,pw0,![pw458,pw459,pw460,pw460]⟩

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_leaf box_111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt120 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half false true

private def pw461 := cornerPower qLo qHi (9582651/8388608:ℚ) (12348213505498,12348213505519) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (7194565/8388608:ℚ) (7839822059389,7839822059405) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw461,pw462,pw462,pw462]⟩

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_leaf box_111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt122 pt121 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)], ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)], ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)], ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)], ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)], ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)], ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)], ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)], ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)], ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]]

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

end HlawkaBroadInteriorFirstChart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
      let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)], ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)], ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)], ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)], ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)], ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)], ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)], ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)], ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)], ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 1 HlawkaBroadInteriorFirstChart1.center x y, ?_⟩
  intro j
  have H := HlawkaBroadInteriorFirstChart1.verified x y hx hy j
  fin_cases j <;> exact H

#print axioms solution
