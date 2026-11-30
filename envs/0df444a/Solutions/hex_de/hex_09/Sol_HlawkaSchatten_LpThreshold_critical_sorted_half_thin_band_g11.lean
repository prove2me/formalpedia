-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:46.46951+00:00
-- url     : https://prove2.me/submissions/ccf67b8e-a360-46f7-9d56-001e71596872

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

namespace HlawkaHalfThinBandBox11000Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(116889/125000:ℚ), (4617/12500:ℚ), (-38059/125000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(878757/6250000:ℚ), (1031109/2500000:ℚ), (5586941/12500000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (311/800:ℚ), (73/800:ℚ), (3/100:ℚ)] ![(753757/6250000:ℚ), (1031109/2500000:ℚ), (5836941/12500000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)] ![(2749403/25000000:ℚ), (2215343/5000000:ℚ), (5586941/12500000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)] ![(2749403/25000000:ℚ), (2115343/5000000:ℚ), (5836941/12500000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (303/800:ℚ), (73/800:ℚ), (3/100:ℚ)] ![(97/800:ℚ), (327/800:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)] ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)] ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)]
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

private def diagRadius : ℚ := (1/256:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (116889/125000:ℚ) (8991247373750,8991247373760) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (133111/125000:ℚ) (11047797622159,11047797622170) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (304497/500000:ℚ) (4556377554740,4556377554767) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (445503/500000:ℚ) (8328421099073,8328421099087) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (554497/500000:ℚ) (11781784955917,11781784955933) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (194363/250000:ℚ) (6709987823759,6709987823780) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (180637/250000:ℚ) (5974602510827,5974602510851) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (319363/250000:ℚ) (14741856800485,14741856800527) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (225667/500000:ℚ) (2833951197310,2833951197337) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (274333/500000:ℚ) (3862006786157,3862006786184) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (475667/500000:ℚ) (9239716512518,9239716512526) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_sharp box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw19 := cornerPower qLo qHi (89187/200000:ℚ) (2780408290240,2780408290267) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (160813/200000:ℚ) (7077665562221,7077665562240) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (239187/200000:ℚ) (13278945671324,13278945671353) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (11531/40000:ℚ) (1392561299019,1392561299041) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (18469/40000:ℚ) (2938057279947,2938057279974) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (41531/40000:ℚ) (10613400128581,10613400128588) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (31531/40000:ℚ) (6858641664126,6858641664146) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_sharp box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half true true

private def pw32 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (70719/250000:ℚ) (1351451257812,1351451257834) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (179281/250000:ℚ) (5903673253807,5903673253831) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (320719/250000:ℚ) (14841187833724,14841187833767) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw33,pw34,pw35,pw33]⟩

private def pw36 := cornerPower qLo qHi (3913/31250:ℚ) (371385258920,371385258931) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5856/15625:ℚ) (2110857590548,2110857590573) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (35163/31250:ℚ) (12056103802545,12056103802563) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (9769/15625:ℚ) (4750237580983,4750237581010) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw36,pw37,pw38,pw39]⟩

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (64/83:ℚ) (8977244369436,8977244369464) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_sharp box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw43] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def pw44 := cornerPower qLo qHi (349311/500000:ℚ) (5664085745114,5664085745139) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (275689/500000:ℚ) (3892306647500,3892306647528) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (724311/500000:ℚ) (17993173203215,17993173203289) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw44,pw45,pw44,pw46]⟩

private def pw47 := cornerPower qLo qHi (46563/125000:ℚ) (2090540681103,2090540681128) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (47187/125000:ℚ) (2135118319274,2135118319299) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (109063/125000:ℚ) (8055983952580,8055983952594) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (140313/125000:ℚ) (12010080964666,12010080964684) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_sharp box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw31,pw53] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half false true

private def pw54 := cornerPower qLo qHi (38737/62500:ℚ) (4685086861820,4685086861847) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (23763/62500:ℚ) (2159481218313,2159481218339) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (101237/62500:ℚ) (21477565698806,21477565698920) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw54,pw55,pw54,pw56]⟩

private def pw57 := cornerPower qLo qHi (146837/500000:ℚ) (1434124218502,1434124218524) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (103163/500000:ℚ) (819584484564,819584484581) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (396837/500000:ℚ) (6933245470367,6933245470387) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (646837/500000:ℚ) (15039666073414,15039666073458) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw32,pw3,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_sharp box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw62,pw63,pw64] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw65 := cornerPower qLo qHi (41889/200000:ℚ) (839308081301,839308081318) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (58111/200000:ℚ) (1410058297925,1410058297947) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (191889/200000:ℚ) (9364886264272,9364886264279) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw65,pw66,pw67,pw67]⟩

private def pw68 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_sharp box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt5 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw62,pw68,pw69] (by decide +kernel) (gx:=gap1Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw70 := cornerPower qLo qHi (413491/2000000:ℚ) (822227190492,822227190509) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (836509/2000000:ℚ) (2511872445916,2511872445943) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (2163491/2000000:ℚ) (11326272325149,11326272325162) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1413491/2000000:ℚ) (5768827991309,5768827991334) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (255831/2000000:ℚ) (384155202029,384155202040) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (494169/2000000:ℚ) (1090643684736,1090643684755) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (2005831/2000000:ℚ) (10046248970084,10046248970087) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1755831/2000000:ℚ) (8135320676527,8135320676541) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw79.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_sharp box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw81,pw82,pw83] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw84 := cornerPower qLo qHi (23193/500000:ℚ) (76961457449,76961457455) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (101807/500000:ℚ) (802575728804,802575728820) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (523193/500000:ℚ) (10745112217502,10745112217511) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (398193/500000:ℚ) (6970832388539,6970832388558) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw84,pw85,pw86,pw87]⟩

private def gap4Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_sharp box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt7 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw89,pw90,pw91] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def box_0011100 : RayRectangle := box_001110.half false false

private def pw92 := cornerPower qLo qHi (333089/1000000:ℚ) (1750958949697,1750958949721) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (291911/1000000:ℚ) (1420502599851,1420502599872) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (833089/1000000:ℚ) (7486845020768,7486845020785) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (1208089/1000000:ℚ) (13493472408676,13493472408706) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (17003/100000:ℚ) (603131288883,603131288898) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (20497/100000:ℚ) (811063651162,811063651178) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (92003/100000:ℚ) (8762489484411,8762489484422) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (104503/100000:ℚ) (10723050818586,10723050818594) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_sharp box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw101,pw83,pw102] (by decide +kernel) (gx:=gap3Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half false true

private def pw103 := cornerPower qLo qHi (26123/200000:ℚ) (397083774479,397083774490) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (23877/200000:ℚ) (344349922257,344349922268) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (176123/200000:ℚ) (8175004592777,8175004592792) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (226123/200000:ℚ) (12147918466374,12147918466393) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw32,pw13,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_sharp box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw80,pw108,pw42] (by decide +kernel) (gx:=gap4Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 false check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw109 := cornerPower qLo qHi (177001/2000000:ℚ) (214263631723,214263631732) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (322999/2000000:ℚ) (555879958776,555879958790) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1927001/2000000:ℚ) (9427703973110,9427703973117) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw109,pw110,pw111,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_sharp box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw80,pw112,pw68] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw113 := cornerPower qLo qHi (98171/2000000:ℚ) (84180197580,84180197586) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (151829/2000000:ℚ) (168018341501,168018341509) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1848171/2000000:ℚ) (8823787742798,8823787742809) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (2098171/2000000:ℚ) (10789081443024,10789081443033) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw32,pw26,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_sharp box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw88,pw83,pw90] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw118 := cornerPower qLo qHi (6971/1000000:ℚ) (3816836712,3816836716) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (118029/1000000:ℚ) (338171444792,338171444802) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1006971/1000000:ℚ) (10110712791189,10110712791192) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (881971/1000000:ℚ) (8194965308804,8194965308818) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw26,pw32,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_sharp box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw27,pw68,pw83] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw123 := cornerPower qLo qHi (190943/4000000:ℚ) (80540975745,80540975751) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (559057/4000000:ℚ) (442063708734,442063708746) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (3940943/4000000:ℚ) (9767004756989,9767004756993) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3690943/4000000:ℚ) (8803368971099,8803368971110) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw26,pw78,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (33283/4000000:ℚ) (5052839612,5052839616) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (216717/4000000:ℚ) (98440263523,98440263530) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (3783283/4000000:ℚ) (9154990853671,9154990853679) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4033283/4000000:ℚ) (10132201352289,10132201352293) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw32,pw78,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw132.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw135 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_sharp box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw117,pw134,pw135] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw136 := cornerPower qLo qHi (112113/4000000:ℚ) (34633616715,34633616719) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (387887/4000000:ℚ) (247668454828,247668454837) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (3862113/4000000:ℚ) (9459170916792,9459170916798) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw78,pw78,![pw136,pw137,pw138,pw138]⟩

private def pw139 := cornerPower qLo qHi (25473/2000000:ℚ) (9921457300,9921457303) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (150473/2000000:ℚ) (165646185241,165646185249) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1974527/2000000:ℚ) (9798884581084,9798884581088) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1849527/2000000:ℚ) (8834050989288,8834050989298) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw78,pw32,![pw139,pw140,pw141,pw142]⟩

private def gap6Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_sharp box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt21 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw122,pw112,pw83] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def pw143 := cornerPower qLo qHi (8111/250000:ℚ) (43672076681,43672076685) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (241889/250000:ℚ) (9490676541592,9490676541598) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw32,pw32,![pw143,pw143,pw144,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_sharp box_0011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw146,pw134,pw112] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw147 := cornerPower qLo qHi (21621/500000:ℚ) (68859172896,68859172902) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (271621/500000:ℚ) (3801669692677,3801669692705) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (728379/500000:ℚ) (18153606639714,18153606639789) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw147,pw148,pw149,pw147]⟩

private def pw150 := cornerPower qLo qHi (100451/500000:ℚ) (785698981244,785698981260) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (649549/500000:ℚ) (15139731477256,15139731477301) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (149549/500000:ℚ) (1476332119194,1476332119216) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw150,pw150,pw151,pw152]⟩

private def gap7Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw155 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_sharp box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt27 pt7 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw153,pw154,pw155] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def box_010100 : RayRectangle := box_01010.half false false

private def pw156 := cornerPower qLo qHi (37843/1000000:ℚ) (55739161798,55739161803) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (287843/1000000:ℚ) (1389255171162,1389255171183) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1212157/1000000:ℚ) (13565558594422,13565558594453) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (462157/1000000:ℚ) (2942415392284,2942415392312) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (116673/1000000:ℚ) (332034350966,332034350976) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1133327/1000000:ℚ) (12194135310172,12194135310191) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (633327/1000000:ℚ) (4848281457245,4848281457272) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw160,pw160,pw161,pw162]⟩

private def gap8Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_sharp box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt29 pt15 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw100,pw102,pw43] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half false true

private def box_0101010 : RayRectangle := box_010101.half true false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def pw163 := cornerPower qLo qHi (70287/2000000:ℚ) (49569994745,49569994749) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (320287/2000000:ℚ) (548500586272,548500586286) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (2179713/2000000:ℚ) (11461170382649,11461170382663) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1429713/2000000:ℚ) (5874114076508,5874114076532) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (149117/2000000:ℚ) (163286500875,163286500882) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2100883/2000000:ℚ) (10811192850696,10811192850705) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1600883/2000000:ℚ) (7027179328369,7027179328389) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw167,pw167,pw168,pw169]⟩

private def gap9Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_sharp box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt31 pt21 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw88,pw82,pw91] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half false true

private def box_010101010 : RayRectangle := box_01010101.half true false

private def box_0101010100 : RayRectangle := box_010101010.half false false

private def pw171 := cornerPower qLo qHi (5407/160000:ℚ) (46586581234,46586581239) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (15407/160000:ℚ) (244929503817,244929503826) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (164593/160000:ℚ) (10458788336799,10458788336805) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (134593/160000:ℚ) (7602794711372,7602794711389) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw26,pw78,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (42801/800000:ℚ) (96494933875,96494933881) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (807199/800000:ℚ) (10143001736049,10143001736053) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (707199/800000:ℚ) (8224847887014,8224847887028) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw78,pw78,![pw175,pw175,pw176,pw177]⟩

private def gap10Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_sharp box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt33 pt25 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw79,pw178,pw15] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half false true

private def box_01010101010 : RayRectangle := box_0101010101.half true false

private def box_010101010100 : RayRectangle := box_01010101010.half false false

private def pw179 := cornerPower qLo qHi (264951/8000000:ℚ) (45120643421,45120643425) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (514951/8000000:ℚ) (129358808045,129358808052) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (7985049/8000000:ℚ) (9970395227396,9970395227399) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (7235049/8000000:ℚ) (8527441486907,8527441486919) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw78,pw131,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (90361/4000000:ℚ) (24605181370,24605181374) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (215361/4000000:ℚ) (97465807452,97465807458) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3909639/4000000:ℚ) (9644326158728,9644326158733) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (3784639/4000000:ℚ) (9160192170270,9160192170279) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw131,pw32,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (343781/8000000:ℚ) (68180532644,68180532650) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (7906219/8000000:ℚ) (9814838867188,9814838867192) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (7406219/8000000:ℚ) (8849406768079,8849406768090) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw187,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw191 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw191.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw190.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw190 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010100 : CornerCheck form profiles criticalQ box_010101010100 :=
  cornerCheck_sharp box_010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw170,pw134,pw31] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_010101010101 : RayRectangle := box_01010101010.half false true

private def pw192 := cornerPower qLo qHi (422611/8000000:ℚ) (94572838908,94572838914) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (172611/8000000:ℚ) (22878016449,22878016453) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (7827389/8000000:ℚ) (9660187150919,9660187150925) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (7577389/8000000:ℚ) (9175754678496,9175754678504) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw32,pw131,![pw192,pw193,pw194,pw195]⟩

private def gap13Cap : ℚ := 4*(pw190.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw190 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010101 : CornerCheck form profiles criticalQ box_010101010101 :=
  cornerCheck_sharp box_010101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt26 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw134,pw83] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_split box_01010101010 false check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half true true

private def pw196 := cornerPower qLo qHi (58567/800000:ℚ) (158626199698,158626199705) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (8567/800000:ℚ) (7537196702,7537196706) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (791433/800000:ℚ) (9830802730553,9830802730557) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (741433/800000:ℚ) (8864772387365,8864772387375) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw32,pw78,![pw196,pw197,pw198,pw199]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw191.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101011 : CornerCheck form profiles criticalQ box_01010101011 :=
  cornerCheck_sharp box_01010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw112,pw31] (by decide +kernel) (gx:=gap6Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_split box_0101010101 true check_01010101010 check_01010101011

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 false check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half true true

private def pw200 := cornerPower qLo qHi (227947/2000000:ℚ) (319940726903,319940726914) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (22053/2000000:ℚ) (7894727292,7894727296) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2022053/2000000:ℚ) (10175328661452,10175328661456) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1772053/2000000:ℚ) (8254770588883,8254770588896) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw32,pw26,![pw200,pw201,pw202,pw203]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw132.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_sharp box_010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw146,pw135,pw15] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 true check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half true true

private def pw204 := cornerPower qLo qHi (195503/1000000:ℚ) (752496980354,752496980370) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (54497/1000000:ℚ) (99356880829,99356880835) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1054497/1000000:ℚ) (10877422889194,10877422889204) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (804497/1000000:ℚ) (7083693515154,7083693515173) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw32,pw13,![pw204,pw205,pw206,pw207]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw79.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_sharp box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw117,pw90,pw91] (by decide +kernel) (gx:=gap2Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 true check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 false check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half true true

private def pw209 := cornerPower qLo qHi (179281/500000:ℚ) (1967891084601,1967891084625) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (70719/500000:ℚ) (450483752603,450483752615) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (570719/500000:ℚ) (12332745896309,12332745896329) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (320719/500000:ℚ) (4947062611252,4947062611278) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw32,pw3,![pw209,pw210,pw211,pw212]⟩

private def gap17Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw214 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_sharp box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw213,pw80,pw214,pw41] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def pw215 := cornerPower qLo qHi (4617/12500:ℚ) (2062643871998,2062643872023) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (20383/12500:ℚ) (21705990655106,21705990655222) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw215,pw215,pw216,pw215]⟩

private def pw217 := cornerPower qLo qHi (17117/25000:ℚ) (5485978252682,5485978252707) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (7883/25000:ℚ) (1605239923104,1605239923127) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (32883/25000:ℚ) (15440463857238,15440463857286) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw217,pw218,pw219,pw218]⟩

private def gap19Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw220 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw221 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw222 := cornerPower (2-qHi) (2-qLo) (64/105:ℚ) (8142599372157,8142599372203) (by decide +kernel)

private def pw223 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_sharp box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt43 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw221,pw222,pw223] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw224 := cornerPower qLo qHi (115533/250000:ℚ) (2942163121721,2942163121748) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (9467/250000:ℚ) (55797535572,55797535577) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (490533/250000:ℚ) (29104708412253,29104708412465) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw224,pw225,pw224,pw226]⟩

private def pw227 := cornerPower qLo qHi (68007/500000:ℚ) (423411370267,423411370279) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (318007/500000:ℚ) (4880924057473,4880924057500) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (818007/500000:ℚ) (21819480343513,21819480343630) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw227,pw227,pw228,pw229]⟩

private def pw230 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw101,pw43,pw231] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw232 := cornerPower qLo qHi (53711/250000:ℚ) (873856988402,873856988420) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (8789/250000:ℚ) (49597942571,49597942576) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (178711/250000:ℚ) (5873951278050,5873951278074) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (366211/250000:ℚ) (18313574299154,18313574299232) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (10357/200000:ℚ) (91635029846,91635029852) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (160357/200000:ℚ) (7045882755910,7045882755930) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (260357/200000:ℚ) (15189393624220,15189393624266) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw236,pw236,pw237,pw238]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_sharp box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw88,pw91,pw154] (by decide +kernel) (gx:=gap8Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw239 := cornerPower qLo qHi (57/625:ℚ) (224714355867,224714355876) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (169/5000:ℚ) (46600237971,46600237976) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2103/2500:ℚ) (7602705181320,7602705181337) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (6081/5000:ℚ) (13637342123980,13637342124011) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (19341/2000000:ℚ) (6412274373,6412274377) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1769341/2000000:ℚ) (8234756192643,8234756192657) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2269341/2000000:ℚ) (12217054695441,12217054695461) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw243,pw243,pw244,pw245]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_sharp box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw79,pw15,pw102] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw246 := cornerPower qLo qHi (14689/500000:ℚ) (37314074736,37314074740) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (16561/500000:ℚ) (45127391508,45127391513) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (452189/500000:ℚ) (8527394784869,8527394784881) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (545939/500000:ℚ) (11494882642771,11494882642785) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw78,pw26,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (45547/4000000:ℚ) (8307427194,8307427197) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3704453/4000000:ℚ) (8854495977774,8854495977784) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4204453/4000000:ℚ) (10822152827257,10822152827266) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw78,pw78,![pw250,pw250,pw251,pw252]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_sharp box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt23 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw170,pw31,pw82] (by decide +kernel) (gx:=gap10Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def pw253 := cornerPower qLo qHi (104303/2000000:ℚ) (92665054678,92665054684) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (20697/2000000:ℚ) (7139291684,7139291687) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1895697/2000000:ℚ) (9186119098814,9186119098822) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (2020697/2000000:ℚ) (10164515582014,10164515582018) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw78,pw32,![pw253,pw254,pw255,pw256]⟩

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_sharp box_1001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt26 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw83,pw135] (by decide +kernel) (gx:=gap10Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pw257 := cornerPower qLo qHi (71859/1000000:ℚ) (154015891596,154015891604) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (53141/1000000:ℚ) (95467138607,95467138613) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (928141/1000000:ℚ) (8885243568807,8885243568817) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (1053141/1000000:ℚ) (10855261552887,10855261552896) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw26,pw32,![pw257,pw258,pw259,pw260]⟩

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_sharp box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw132,pw31,pw90] (by decide +kernel) (gx:=gap15Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def pw261 := cornerPower qLo qHi (55637/500000:ℚ) (308013515884,308013515895) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (69363/500000:ℚ) (436870161398,436870161410) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (444363/500000:ℚ) (8294668236675,8294668236688) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (569363/500000:ℚ) (12286335622696,12286335622716) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw261,pw262,pw263,pw264]⟩

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_sharp box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt54 pt48 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw122,pw15,pw214] (by decide +kernel) (gx:=gap16Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def pw265 := cornerPower qLo qHi (23763/125000:ℚ) (719827072770,719827072786) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (38737/125000:ℚ) (1561695620605,1561695620628) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (101237/125000:ℚ) (7159188566302,7159188566321) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (163737/125000:ℚ) (15339667886963,15339667887010) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt55 pt46 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw269,pw91,pw222] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def pw270 := cornerPower qLo qHi (38059/125000:ℚ) (1518594883180,1518594883202) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (288059/125000:ℚ) (37554512558511,37554512558848) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw270,pw270,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (86941/250000:ℚ) (1874793020874,1874793020898) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (163059/250000:ℚ) (5079705256755,5079705256781) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (413059/250000:ℚ) (22163383958406,22163383958527) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw272,pw273,pw273,pw274]⟩

private def pw275 := cornerPower (2-qHi) (2-qLo) (16/37:ℚ) (7061426198534,7061426198600) (by decide +kernel)

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_sharp box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw223,pw41,pw275] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def pw276 := cornerPower qLo qHi (580271/8000000:ℚ) (156314772524,156314772531) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (169729/8000000:ℚ) (22275551369,22275551372) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7669729/8000000:ℚ) (9353612785508,9353612785515) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (7919729/8000000:ℚ) (9841434211895,9841434211899) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw78,pw131,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_sharp box_11000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt38 pt53 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw145,pw280,pw112] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw281 := cornerPower qLo qHi (74333/800000:ℚ) (231453631279,231453631288) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (25667/800000:ℚ) (42905990685,42905990690) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (775667/800000:ℚ) (9522220813846,9522220813852) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw78,pw78,![pw281,pw282,pw283,pw283]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_sharp box_11000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw145,pw134,pw134] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw284 := cornerPower qLo qHi (90099/800000:ℚ) (313956217082,313956217093) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (59901/800000:ℚ) (164390829568,164390829576) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (759901/800000:ℚ) (9217286322909,9217286322917) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (809901/800000:ℚ) (10196867771215,10196867771219) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw26,pw78,![pw284,pw285,pw286,pw287]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_sharp box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt60 pt54 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw170,pw280,pw135] (by decide +kernel) (gx:=gap15Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw288 := cornerPower qLo qHi (133681/1000000:ℚ) (411958267921,411958267933) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (53819/1000000:ℚ) (97404843516,97404843522) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (991319/1000000:ℚ) (9862759172774,9862759172778) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (928819/1000000:ℚ) (8895533129547,8895533129557) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw78,pw26,![pw288,pw289,pw290,pw291]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_sharp box_1100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw132,pw112,pw280] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw292 := cornerPower qLo qHi (306777/2000000:ℚ) (512285567666,512285567679) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (193223/2000000:ℚ) (246211734930,246211734939) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (1943223/2000000:ℚ) (9553803699987,9553803699993) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw292,pw293,pw294,pw294]⟩

private def pw295 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_sharp box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw295,pw146,pw134,pw112] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw296 := cornerPower qLo qHi (121631/800000:ℚ) (505159152929,505159152942) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (128369/800000:ℚ) (550226520424,550226520437) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (728369/800000:ℚ) (8618485438644,8618485438655) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (878369/800000:ℚ) (11596552369043,11596552369057) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw78,![pw296,pw297,pw298,pw299]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_sharp box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt61 pt55 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw295,pw117,pw31,pw90] (by decide +kernel) (gx:=gap16Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw300 := cornerPower qLo qHi (385607/2000000:ℚ) (736095131822,736095131838) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (364393/2000000:ℚ) (672951362275,672951362290) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1864393/2000000:ℚ) (8946856676322,8946856676331) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (2114393/2000000:ℚ) (10921590908988,10921590908997) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_sharp box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw304,pw280,pw17] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw305 := cornerPower qLo qHi (430421/2000000:ℚ) (876220875263,876220875280) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (194579/2000000:ℚ) (248955950697,248955950706) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (2069579/2000000:ℚ) (10556984504899,10556984504906) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1694579/2000000:ℚ) (7690120420620,7690120420636) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw78,pw13,![pw305,pw306,pw307,pw308]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_sharp box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw146,pw135,pw15] (by decide +kernel) (gx:=gap10Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw309 := cornerPower qLo qHi (117459/500000:ℚ) (1006759919596,1006759919614) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (70041/500000:ℚ) (443657685224,443657685237) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (507541/500000:ℚ) (10240096327440,10240096327444) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (445041/500000:ℚ) (8314736211170,8314736211183) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw309,pw310,pw311,pw312]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_sharp box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt66 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw122,pw68,pw280] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw313 := cornerPower qLo qHi (274333/1000000:ℚ) (1287335595384,1287335595405) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (225667/1000000:ℚ) (944650399102,944650399120) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (975667/1000000:ℚ) (9617085180161,9617085180166) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw313,pw314,pw315,pw315]⟩

private def pw316 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw317 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_sharp box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw316,pw317,pw112,pw135] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw318 := cornerPower qLo qHi (397977/1000000:ℚ) (2321613356866,2321613356892) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (227023/1000000:ℚ) (953662866332,953662866350) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (1102023/1000000:ℚ) (11664620444345,11664620444360) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (727023/1000000:ℚ) (6033356811454,6033356811478) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw323 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_sharp box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw317,pw323,pw91] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw324 := cornerPower qLo qHi (27337/62500:ℚ) (2696458503708,2696458503735) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (9769/31250:ℚ) (1583412526993,1583412527015) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (66413/62500:ℚ) (11010330228402,11010330228412) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (12697/15625:ℚ) (7197222230329,7197222230348) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw329 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_sharp box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt68 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw328,pw329,pw17,pw280] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw330 := cornerPower qLo qHi (543267/2000000:ℚ) (1267315663377,1267315663397) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (706733/2000000:ℚ) (1922888758645,1922888758669) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (1706733/2000000:ℚ) (7777723371343,7777723371359) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (2456733/2000000:ℚ) (13854200642267,13854200642300) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw330,pw331,pw332,pw333]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_sharp box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt65 pt56 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw316,pw213,pw15,pw214] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw334 := cornerPower qLo qHi (353163/1000000:ℚ) (1921133912575,1921133912599) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (396837/1000000:ℚ) (2311081823454,2311081823480) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (896837/1000000:ℚ) (8414972442082,8414972442095) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (1146837/1000000:ℚ) (12425330716418,12425330716439) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_sharp box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt68 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw213,pw322,pw280,pw338] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def box_11001100 : RayRectangle := box_1100110.half true false

private def pw339 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (28469/80000:ℚ) (1944460628186,1944460628210) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (21531/80000:ℚ) (1248908164351,1248908164372) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (81531/80000:ℚ) (10305015537152,10305015537157) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (71531/80000:ℚ) (8374861872044,8374861872057) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw13,pw339,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (78437/250000:ℚ) (1592574322019,1592574322041) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (77813/250000:ℚ) (1572540237680,1572540237703) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (234063/250000:ℚ) (9008626780988,9008626780998) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (265313/250000:ℚ) (10988069273442,10988069273452) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw339,pw13,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (158111/400000:ℚ) (2296703514961,2296703514986) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (141889/400000:ℚ) (1934597072889,1934597072913) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (391889/400000:ℚ) (9680520715558,9680520715563) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw339,pw339,![pw348,pw349,pw350,pw350]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_sharp box_11001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw213,pw178,pw135] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half true true

private def pw351 := cornerPower qLo qHi (476807/1000000:ℚ) (3091612957423,3091612957451) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (398193/1000000:ℚ) (2323610796178,2323610796204) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (1023193/1000000:ℚ) (10370086040010,10370086040016) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (898193/1000000:ℚ) (8435147269837,8435147269849) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw339,pw3,![pw351,pw352,pw353,pw354]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw100.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw355 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_sharp box_11001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt70 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw355,pw322,pw16,pw280] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 true check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw356 := cornerPower qLo qHi (173877/400000:ℚ) (2670129168908,2670129168935) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (176123/400000:ℚ) (2725001530924,2725001530951) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (376123/400000:ℚ) (9070553600200,9070553600209) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (426123/400000:ℚ) (11054696409651,11054696409661) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw339,![pw356,pw357,pw358,pw359]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_sharp box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt75 pt72 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw328,pw40,pw280,pw323] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def pw360 := cornerPower qLo qHi (258111/500000:ℚ) (3506361065640,3506361065667) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (241889/500000:ℚ) (3163558847195,3163558847223) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (491889/500000:ℚ) (9744110041185,9744110041190) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw360,pw361,pw362,pw362]⟩

private def pw363 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_sharp box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw363,pw355,pw178,pw16] (by decide +kernel) (gx:=gap22Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 true check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def pw364 := cornerPower qLo qHi (76351/100000:ℚ) (6520272413710,6520272413731) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (48649/100000:ℚ) (3191713451067,3191713451094) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (123649/100000:ℚ) (13999697677588,13999697677623) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw364,pw365,pw366,pw365]⟩

private def pw367 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw368 := cornerPower (2-qHi) (2-qLo) (64/85:ℚ) (8888965357682,8888965357712) (by decide +kernel)

private def pw369 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt70 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw367,pw14,pw368,pw369] (by decide +kernel) (gx:=gap8Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw370 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (600451/1000000:ℚ) (4455487804405,4455487804432) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (399549/1000000:ℚ) (2336164751798,2336164751824) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (1149549/1000000:ℚ) (12471933849534,12471933849556) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (649549/1000000:ℚ) (5046577159097,5046577159123) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw13,pw370,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (319933/500000:ℚ) (4927860333942,4927860333968) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (242567/500000:ℚ) (3177624640710,3177624640738) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (555067/500000:ℚ) (11800986505328,11800986505344) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (367567/500000:ℚ) (6140389614825,6140389614848) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw339,pw370,![pw375,pw376,pw377,pw378]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_sharp box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt80 pt76 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw14,pw323,pw29] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half false true

private def pw379 := cornerPower qLo qHi (679281/1000000:ℚ) (5417572146227,5417572146253) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (570719/1000000:ℚ) (4110915298773,4110915298801) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (1070719/1000000:ℚ) (11143832340605,11143832340616) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (820719/1000000:ℚ) (7311415760281,7311415760299) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw3,pw370,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_sharp box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw383,pw69,pw280] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def pw384 := cornerPower qLo qHi (42117/50000:ℚ) (7619041899025,7619041899042) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (32883/50000:ℚ) (5146821285758,5146821285784) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (57883/50000:ℚ) (12611697475548,12611697475571) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw384,pw385,pw386,pw385]⟩

private def pw387 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw387.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw387 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw388 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw389 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw390 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_sharp box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt79 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw389,pw390,pw369] (by decide +kernel) (gx:=gap18Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw391 := cornerPower qLo qHi (510823/1000000:ℚ) (3448415530074,3448415530102) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (739177/1000000:ℚ) (6194000088767,6194000088790) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (1489177/1000000:ℚ) (18798077331351,18798077331434) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw391,pw392,pw392,pw393]⟩

private def pw394 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private def pw395 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_sharp box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt72 pt58 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw394,pw387,pw29,pw395] (by decide +kernel) (gx:=gap20Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw396 := cornerPower qLo qHi (431993/1000000:ℚ) (2643895307528,2643895307555) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (568007/1000000:ℚ) (4079996653560,4079996653587) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (818007/1000000:ℚ) (7273160114539,7273160114558) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (1318007/1000000:ℚ) (15490487454054,15490487454103) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw370,pw13,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (205409/400000:ℚ) (3477343751423,3477343751451) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (244591/400000:ℚ) (4585862970104,4585862970131) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (344591/400000:ℚ) (7895217011483,7895217011498) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (494591/400000:ℚ) (13999473363904,13999473363938) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw370,pw339,![pw400,pw401,pw402,pw403]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_sharp box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt77 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw394,pw230,pw31,pw368] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw404 := cornerPower qLo qHi (148763/250000:ℚ) (4392158468256,4392158468283) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (163737/250000:ℚ) (5113222629000,5113222629026) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (226237/250000:ℚ) (8535914798150,8535914798162) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (288737/250000:ℚ) (12564902047548,12564902047570) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw370,pw3,![pw404,pw405,pw406,pw407]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_sharp box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt78 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw223,pw280,pw390] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def pw408 := cornerPower qLo qHi (336941/500000:ℚ) (5349483347600,5349483347625) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (413059/500000:ℚ) (7387794652838,7387794652856) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (663059/500000:ℚ) (15641850930185,15641850930235) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw408,pw409,pw409,pw410]⟩

private def pw411 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw369,pw29,pw411] (by decide +kernel) (gx:=gap24Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def box_111100000 : RayRectangle := box_11110000.half true false

private def pw412 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (2227947/4000000:ℚ) (3955247275520,3955247275547) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (2022053/4000000:ℚ) (3391776220482,3391776220510) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (4022053/4000000:ℚ) (10087523744747,10087523744750) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (3772053/4000000:ℚ) (9111956977126,9111956977134) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw3,pw412,![pw413,pw414,pw415,pw416]⟩

private def pw417 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (555637/1000000:ℚ) (3940066530859,3940066530887) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (569363/1000000:ℚ) (4095445207569,4095445207596) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (944363/1000000:ℚ) (9132636853076,9132636853085) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1069363/1000000:ℚ) (11121472082292,11121472082303) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw417,pw3,![pw418,pw419,pw420,pw421]⟩

private def pw422 := cornerPower qLo qHi (2385607/4000000:ℚ) (4407959423702,4407959423729) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (2364393/4000000:ℚ) (4345994228358,4345994228386) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (3864393/4000000:ℚ) (9468023232828,9468023232835) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (4114393/4000000:ℚ) (10457048055688,10457048055694) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw417,pw412,![pw422,pw423,pw424,pw425]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw426 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_sharp box_111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt89 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw426,pw112,pw16] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half true true

private def pw427 := cornerPower qLo qHi (1195503/2000000:ℚ) (4423781311285,4423781311312) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1054497/2000000:ℚ) (3625807629731,3625807629759) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (2054497/2000000:ℚ) (10435307586842,10435307586848) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (1804497/2000000:ℚ) (8495592104807,8495592104820) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw3,pw417,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (1274333/2000000:ℚ) (4894949783657,4894949783684) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (1225667/2000000:ℚ) (4601991722663,4601991722690) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1975667/2000000:ℚ) (9807852893598,9807852893602) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw417,pw417,![pw431,pw432,pw433,pw433]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw62.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_sharp box_111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt91 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw230,pw178,pw178] (by decide +kernel) (gx:=gap25Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 true check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw434 := cornerPower qLo qHi (1353163/2000000:ℚ) (5383488017922,5383488017948) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1396837/2000000:ℚ) (5661470972286,5661470972311) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (1896837/2000000:ℚ) (9194876260445,9194876260454) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (2146837/2000000:ℚ) (11188396057307,11188396057319) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw370,pw417,![pw434,pw435,pw436,pw437]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw230.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_sharp box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt93 pt87 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw61,pw134,pw323] (by decide +kernel) (gx:=gap28Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw438 := cornerPower qLo qHi (89837/125000:ℚ) (5924198003104,5924198003128) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (41019/62500:ℚ) (5130011805539,5130011805565) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (128913/125000:ℚ) (10500679929869,10500679929875) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (14161/15625:ℚ) (8556196079126,8556196079138) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw417,pw370,![pw438,pw439,pw440,pw441]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_sharp box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt82 pt93 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw389,pw16,pw134] (by decide +kernel) (gx:=gap25Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def pw442 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (108469/160000:ℚ) (5400520158045,5400520158070) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (101531/160000:ℚ) (4863356615960,4863356615986) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (161531/160000:ℚ) (10152084990172,10152084990176) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (151531/160000:ℚ) (9174144444105,9174144444113) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw417,pw442,![pw443,pw444,pw445,pw446]⟩

private def pw447 := cornerPower qLo qHi (573877/800000:ℚ) (5906573455355,5906573455379) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (576123/800000:ℚ) (5943254535381,5943254535405) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (776123/800000:ℚ) (9531094854810,9531094854816) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (826123/800000:ℚ) (10522470531931,10522470531937) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw370,pw442,![pw447,pw448,pw449,pw450]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw230.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_sharp box_111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt96 pt94 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw52,pw112,pw16] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half true true

private def pw451 := cornerPower qLo qHi (758111/1000000:ℚ) (6447346261266,6447346261288) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (741889/1000000:ℚ) (6230057703448,6230057703471) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (991889/1000000:ℚ) (9871749010885,9871749010888) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw370,pw370,![pw451,pw452,pw453,pw453]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw220.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw220 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_sharp box_111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt95 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw367,pw387,pw68,pw68] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 true check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw454 := cornerPower qLo qHi (1510823/2000000:ℚ) (6410996818744,6410996818766) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1739177/2000000:ℚ) (8013359545832,8013359545847) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (2489177/2000000:ℚ) (14145304602028,14145304602064) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw0,pw417,![pw454,pw455,pw455,pw456]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_sharp box_1111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt94 pt88 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw367,pw63,pw31,pw368] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw457 := cornerPower qLo qHi (836941/1000000:ℚ) (7541786362982,7541786362999) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (913059/1000000:ℚ) (8657492924686,8657492924697) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (1163059/1000000:ℚ) (12705047933024,12705047933048) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw370,![pw457,pw458,pw458,pw459]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_sharp box_1111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw108,pw134,pw390] (by decide +kernel) (gx:=gap24Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw460 := cornerPower qLo qHi (176351/200000:ℚ) (8191784522843,8191784522857) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (148649/200000:ℚ) (6248115463009,6248115463032) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (223649/200000:ℚ) (11937936635720,11937936635737) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw417,pw0,![pw460,pw461,pw462,pw461]⟩

private def pw463 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt83 pt95 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw387,pw463,pw108] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def pw464 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (1600451/2000000:ℚ) (7024174014039,7024174014059) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (1399549/2000000:ℚ) (5678902630983,5678902631008) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (2149549/2000000:ℚ) (11210805850117,11210805850129) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (1649549/2000000:ℚ) (7368760974654,7368760974672) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw417,pw464,![pw465,pw466,pw467,pw468]⟩

private def pw469 := cornerPower qLo qHi (1679281/2000000:ℚ) (7580377807477,7580377807495) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (1570719/2000000:ℚ) (6818479038486,6818479038506) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (2070719/2000000:ℚ) (10566202822693,10566202822700) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (1820719/2000000:ℚ) (8616958896850,8616958896862) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw370,pw464,![pw469,pw470,pw471,pw472]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw387.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw387 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_sharp box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt102 pt98 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw43,pw16,pw134] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw473 := cornerPower qLo qHi (92117/100000:ℚ) (8779704471496,8779704471506) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (82883/100000:ℚ) (7426271370131,7426271370148) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (107883/100000:ℚ) (11277927351635,11277927351647) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw370,pw0,![pw473,pw474,pw475,pw474]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw63.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_sharp box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt101 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw388,pw69,pw108] (by decide +kernel) (gx:=gap28Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def box_1111110000 : RayRectangle := box_111111000.half false false

private def pw476 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (3195503/4000000:ℚ) (7005405026365,7005405026385) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (3054497/4000000:ℚ) (6521818896951,6521818896973) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (4054497/4000000:ℚ) (10216798122252,10216798122257) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (3804497/4000000:ℚ) (9236487880261,9236487880269) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw370,pw476,![pw477,pw478,pw479,pw480]⟩

private def pw481 := cornerPower qLo qHi (1555637/2000000:ℚ) (6715002016104,6715002016125) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (1569363/2000000:ℚ) (6809151694192,6809151694213) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (1944363/2000000:ℚ) (9562688589275,9562688589281) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (2069363/2000000:ℚ) (10555238210906,10555238210913) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw476,pw370,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (3274333/4000000:ℚ) (7281282536033,7281282536051) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (3225667/4000000:ℚ) (7110503829588,7110503829607) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (3975667/4000000:ℚ) (9903754462423,9903754462427) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw476,pw476,![pw485,pw486,pw487,pw487]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw387.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw387 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_sharp box_1111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw41,pw112,pw68] (by decide +kernel) (gx:=gap33Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1111110001 : RayRectangle := box_111111000.half false true

private def pw488 := cornerPower qLo qHi (398763/500000:ℚ) (6986654579493,6986654579513) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (413737/500000:ℚ) (7407023790623,7407023790641) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (476237/500000:ℚ) (9257271544827,9257271544835) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (538737/500000:ℚ) (11255468101892,11255468101903) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw464,pw370,![pw488,pw489,pw490,pw491]⟩

private def pw492 := cornerPower qLo qHi (3353163/4000000:ℚ) (7561072998286,7561072998303) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (3396837/4000000:ℚ) (7717754983627,7717754983644) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (3896837/4000000:ℚ) (9594320894769,9594320894775) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (4146837/4000000:ℚ) (10588043476269,10588043476276) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw464,pw476,![pw492,pw493,pw494,pw495]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw41.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw496 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_sharp box_1111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw496,pw134,pw16] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 false check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half true true

private def box_1111110010 : RayRectangle := box_111111001.half false false

private def pw497 := cornerPower qLo qHi (214837/250000:ℚ) (7864306758658,7864306758674) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (103519/125000:ℚ) (7416645275945,7416645275963) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (253913/250000:ℚ) (10249211566822,10249211566827) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (14893/15625:ℚ) (9267718000352,9267718000359) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw476,pw464,![pw497,pw498,pw499,pw500]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_sharp box_1111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt103 pt107 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw496,pw388,pw68,pw134] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half false true

private def box_11111100110 : RayRectangle := box_1111110011.half true false

private def pw501 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (268469/320000:ℚ) (7570723131905,7570723131922) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (261531/320000:ℚ) (7262979221793,7262979221811) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (321531/320000:ℚ) (10075936592245,10075936592248) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (311531/320000:ℚ) (9583788762329,9583788762335) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw476,pw501,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (1373877/1600000:ℚ) (7854520111537,7854520111553) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (1376123/1600000:ℚ) (7874881533574,7874881533590) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (1576123/1600000:ℚ) (9764508580387,9764508580391) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (1626123/1600000:ℚ) (10260007799843,10260007799847) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw464,pw501,![pw506,pw507,pw508,pw509]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw41.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100110 : CornerCheck form profiles criticalQ box_11111100110 :=
  cornerCheck_sharp box_11111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt111 pt109 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw496,pw63,pw112,pw68] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11111100111 : RayRectangle := box_1111110011.half true true

private def pw510 := cornerPower qLo qHi (1758111/2000000:ℚ) (8152070517378,8152070517393) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (1741889/2000000:ℚ) (8033173789938,8033173789953) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (1991889/2000000:ℚ) (9935798132649,9935798132653) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw464,pw464,![pw510,pw511,pw512,pw512]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw388.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100111 : CornerCheck form profiles criticalQ box_11111100111 :=
  cornerCheck_sharp box_11111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt110 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw63,pw178,pw178] (by decide +kernel) (gx:=gap34Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_split box_1111110011 true check_11111100110 check_11111100111

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 false check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw513 := cornerPower qLo qHi (1836941/2000000:ℚ) (8738959888067,8738959888078) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (1913059/2000000:ℚ) (9319822430414,9319822430422) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (2163059/2000000:ℚ) (11322687984481,11322687984493) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw464,![pw513,pw514,pw514,pw515]⟩

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_sharp box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt113 pt100 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw83,pw134,pw463] (by decide +kernel) (gx:=gap32Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw516 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (3521621/4000000:ℚ) (8171918616164,8171918616178) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (3228379/4000000:ℚ) (7119981384077,7119981384097) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (4228379/4000000:ℚ) (10919924922893,10919924922903) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (3478379/4000000:ℚ) (8013450831115,8013450831129) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw370,pw516,![pw517,pw518,pw519,pw520]⟩

private def pw521 := cornerPower qLo qHi (3679281/4000000:ℚ) (8759323436220,8759323436231) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (3570719/4000000:ℚ) (8353231290392,8353231290405) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (4070719/4000000:ℚ) (10281662888474,10281662888479) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (3820719/4000000:ℚ) (9298987009232,9298987009239) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw464,pw516,![pw521,pw522,pw523,pw524]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw63.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_sharp box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt115 pt113 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw29,pw135,pw134] (by decide +kernel) (gx:=gap31Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw525 := cornerPower qLo qHi (192117/200000:ℚ) (9382528643058,9382528643065) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (182883/200000:ℚ) (8677880263906,8677880263917) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (207883/200000:ℚ) (10631876020283,10631876020291) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw464,pw0,![pw525,pw526,pw527,pw526]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt104 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw108,pw82,pw83] (by decide +kernel) (gx:=gap31Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def pw528 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (7195503/8000000:ℚ) (8453684452171,8453684452184) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (7054497/8000000:ℚ) (8192625693322,8192625693336) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (8054497/8000000:ℚ) (10108184545219,10108184545223) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (7804497/8000000:ℚ) (9615446783109,9615446783115) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw464,pw528,![pw529,pw530,pw531,pw532]⟩

private def pw533 := cornerPower qLo qHi (898763/1000000:ℚ) (8443633160771,8443633160784) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (913737/1000000:ℚ) (8667684382031,8667684382042) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (976237/1000000:ℚ) (9625991737953,9625991737959) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (1038737/1000000:ℚ) (10620886297489,10620886297497) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw516,pw464,![pw533,pw534,pw535,pw536]⟩

private def pw537 := cornerPower qLo qHi (7353163/8000000:ℚ) (8749139475587,8749139475598) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (7396837/8000000:ℚ) (8831645618939,8831645618950) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (7896837/8000000:ℚ) (9796385400293,9796385400297) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (8146837/8000000:ℚ) (10292471720776,10292471720781) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw516,pw528,![pw537,pw538,pw539,pw540]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw63.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_sharp box_11111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt118 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw15,pw112,pw68] (by decide +kernel) (gx:=gap37Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def box_111111110010 : RayRectangle := box_11111111001.half false false

private def pw541 := cornerPower qLo qHi (7274333/8000000:ℚ) (8600943730552,8600943730564) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (7225667/8000000:ℚ) (8509921776853,8509921776866) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (7975667/8000000:ℚ) (9951834289668,9951834289671) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw528,pw528,![pw541,pw542,pw543,pw543]⟩

private def pw544 := cornerPower qLo qHi (464837/500000:ℚ) (8908515168084,8908515168094) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (228519/250000:ℚ) (8672781769987,8672781769999) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (503913/500000:ℚ) (10124322779225,10124322779229) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (15259/15625:ℚ) (9631290238888,9631290238893) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw528,pw516,![pw544,pw545,pw546,pw547]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw29.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_sharp box_111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt116 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw108,pw178,pw134] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half false true

private def box_1111111100110 : RayRectangle := box_111111110011.half true false

private def pw548 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (588469/640000:ℚ) (8754230909348,8754230909358) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (581531/640000:ℚ) (8591209345351,8591209345363) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (641531/640000:ℚ) (10037941794228,10037941794231) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (631531/640000:ℚ) (9791078125366,9791078125370) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw528,pw548,![pw549,pw550,pw551,pw552]⟩

private def pw553 := cornerPower qLo qHi (2973877/3200000:ℚ) (8903390793537,8903390793547) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (2976123/3200000:ℚ) (8914050790725,8914050790735) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (3176123/3200000:ℚ) (9881995392748,9881995392752) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (3226123/3200000:ℚ) (10129696007437,10129696007441) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw516,pw548,![pw553,pw554,pw555,pw556]⟩

private def pw557 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw29.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_sharp box_1111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt123 pt120 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw15,pw112,pw178] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_1111111100111 : RayRectangle := box_111111110011.half true true

private def pw558 := cornerPower qLo qHi (3758111/4000000:ℚ) (9058634789829,9058634789838) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (3741889/4000000:ℚ) (8996738080221,8996738080230) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (3991889/4000000:ℚ) (9967879989248,9967879989251) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw516,pw516,![pw558,pw559,pw560,pw560]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) pw108.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_sharp box_1111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt122 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw15,pw112,pw112] (by decide +kernel) (gx:=gap40Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 true check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 false check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw561 := cornerPower qLo qHi (3836941/4000000:ℚ) (9361641556318,9361641556326) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (3913059/4000000:ℚ) (9657701085584,9657701085589) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (4163059/4000000:ℚ) (10653766644123,10653766644130) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw516,![pw561,pw562,pw562,pw563]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt125 pt114 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw280,pw134,pw82] (by decide +kernel) (gx:=gap38Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw564 := cornerPower qLo qHi (392117/400000:ℚ) (9689448904516,9689448904521) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (382883/400000:ℚ) (9330294872615,9330294872622) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (407883/400000:ℚ) (10314152055868,10314152055874) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw516,pw0,![pw564,pw565,pw566,pw565]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt117 pt125 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw83,pw68,pw134] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def pw567 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (15195503/16000000:ℚ) (9214866981069,9214866981077) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (15054497/16000000:ℚ) (9079706806132,9079706806141) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (16054497/16000000:ℚ) (10054038568242,10054038568246) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (15804497/16000000:ℚ) (9807027721718,9807027721722) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw516,pw567,![pw568,pw569,pw570,pw571]⟩

private def pw572 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (1898763/2000000:ℚ) (9209678249871,9209678249879) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (1913737/2000000:ℚ) (9325058108935,9325058108942) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (1976237/2000000:ℚ) (9812338185263,9812338185267) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (2038737/2000000:ℚ) (10308717871445,10308717871450) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw572,pw516,![pw573,pw574,pw575,pw576]⟩

private def pw577 := cornerPower qLo qHi (15353163/16000000:ℚ) (9366861717280,9366861717287) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (15396837/16000000:ℚ) (9409128505719,9409128505726) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (15896837/16000000:ℚ) (9897999462460,9897999462464) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (16146837/16000000:ℚ) (10145846901975,10145846901979) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw572,pw567,![pw577,pw578,pw579,pw580]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw15.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw15.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_sharp box_1111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt128 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw83,pw112,pw178] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def box_11111111110010 : RayRectangle := box_1111111111001.half false false

private def pw581 := cornerPower qLo qHi (7679281/8000000:ℚ) (9372082952161,9372082952168) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (7570719/8000000:ℚ) (9162956292742,9162956292751) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (8070719/8000000:ℚ) (10140470512950,10140470512954) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (7820719/8000000:ℚ) (9647143319389,9647143319394) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw516,pw572,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (15274333/16000000:ℚ) (9290749632410,9290749632418) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (15225667/16000000:ℚ) (9243876058652,9243876058660) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (15975667/16000000:ℚ) (9975906416241,9975906416244) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw567,pw567,![pw585,pw586,pw587,pw587]⟩

private def pw588 := cornerPower qLo qHi (964837/1000000:ℚ) (9448439643245,9448439643252) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (478519/500000:ℚ) (9327676355140,9327676355147) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (1003913/1000000:ℚ) (10062090524398,10062090524401) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (15442/15625:ℚ) (9815006112370,9815006112375) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw567,pw572,![pw588,pw589,pw590,pw591]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw31.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_sharp box_11111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw83,pw112,pw134] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half false true

private def box_111111111100110 : RayRectangle := box_11111111110011.half true false

private def pw592 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (1228469/1280000:ℚ) (9369472200490,9369472200497) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (1221531/1280000:ℚ) (9285741317453,9285741317461) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (1281531/1280000:ℚ) (10018964268357,10018964268361) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (1271531/1280000:ℚ) (9895335565288,9895335565292) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw567,pw592,![pw593,pw594,pw595,pw596]⟩

private def pw597 := cornerPower qLo qHi (6173877/6400000:ℚ) (9445821060687,9445821060693) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (6176123/6400000:ℚ) (9451268052088,9451268052094) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (6376123/6400000:ℚ) (9940933072852,9940933072856) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (6426123/6400000:ℚ) (10064770901069,10064770901072) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw572,pw592,![pw597,pw598,pw599,pw600]⟩

private def pw601 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (123/128:ℚ) pw31.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_sharp box_111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt134 pt130 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw83,pw112,pw112] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111111100111 : RayRectangle := box_11111111110011.half true true

private def pw602 := cornerPower qLo qHi (7758111/8000000:ℚ) (9525024758919,9525024758925) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (7741889/8000000:ℚ) (9493477055237,9493477055243) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (7991889/8000000:ℚ) (9983935227365,9983935227368) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw572,pw572,![pw602,pw603,pw604,pw604]⟩

private def pw605 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (31/32:ℚ) pw605.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw605 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_sharp box_111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt133 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw83,pw112,pw112] (by decide +kernel) (gx:=gap45Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 true check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 false check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def pw606 := cornerPower qLo qHi (7836941/8000000:ℚ) (9678878337991,9678878337996) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (7913059/8000000:ℚ) (9828300548133,9828300548137) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (8163059/8000000:ℚ) (10324973477039,10324973477045) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw0,pw572,![pw606,pw607,pw607,pw608]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw83.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt136 pt126 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw134,pw134,pw68] (by decide +kernel) (gx:=gap48Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw609 := cornerPower qLo qHi (792117/800000:ℚ) (9844272484828,9844272484832) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (782883/800000:ℚ) (9663006020470,9663006020475) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (807883/800000:ℚ) (10156627742430,10156627742434) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw572,pw0,![pw609,pw610,pw611,pw610]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt127 pt136 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw280,pw178,pw134] (by decide +kernel) (gx:=gap43Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def box_111111111111000 : RayRectangle := box_11111111111100.half true false

private def pw612 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (31195503/32000000:ℚ) (9604472278263,9604472278268) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (31054497/32000000:ℚ) (9535755434168,9535755434174) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (32054497/32000000:ℚ) (10027005848565,10027005848569) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (31804497/32000000:ℚ) (9903340388884,9903340388888) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw572,pw612,![pw613,pw614,pw615,pw616]⟩

private def pw617 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (3898763/4000000:ℚ) (9601837816808,9601837816813) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (3913737/4000000:ℚ) (9660353418631,9660353418636) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (3976237/4000000:ℚ) (9906005081116,9906005081120) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (4038737/4000000:ℚ) (10153925909906,10153925909910) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw617,pw572,![pw618,pw619,pw620,pw621]⟩

private def pw622 := cornerPower qLo qHi (31353163/32000000:ℚ) (9681520580391,9681520580396) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (31396837/32000000:ℚ) (9702904191277,9702904191282) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (31896837/32000000:ℚ) (9948951486792,9948951486795) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (32146837/32000000:ℚ) (10072826027581,10072826027585) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw617,pw612,![pw622,pw623,pw624,pw625]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw83.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw83.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_sharp box_111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt139 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw280,pw112,pw112] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111111111111001 : RayRectangle := box_11111111111100.half true true

private def box_1111111111110010 : RayRectangle := box_111111111111001.half false false

private def pw626 := cornerPower qLo qHi (15679281/16000000:ℚ) (9684163088957,9684163088962) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (15570719/16000000:ℚ) (9578103108203,9578103108209) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (16070719/16000000:ℚ) (10070144859320,10070144859324) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (15820719/16000000:ℚ) (9822986897328,9822986897332) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw572,pw617,![pw626,pw627,pw628,pw629]⟩

private def pw630 := cornerPower qLo qHi (31274333/32000000:ℚ) (9642968028249,9642968028254) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (31225667/32000000:ℚ) (9619195817819,9619195817825) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (31975667/32000000:ℚ) (9987950526819,9987950526822) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw612,pw612,![pw630,pw631,pw632,pw632]⟩

private def pw633 := cornerPower qLo qHi (1964837/2000000:ℚ) (9722776268042,9722776268047) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (978519/1000000:ℚ) (9661679685952,9661679685958) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (2003913/2000000:ℚ) (10031027531555,10031027531558) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (31067/31250:ℚ) (9907343696473,9907343696477) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw612,pw617,![pw633,pw634,pw635,pw636]⟩

private def pw637 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw637.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw637 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110010 : CornerCheck form profiles criticalQ box_1111111111110010 :=
  cornerCheck_sharp box_1111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt142 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw280,pw112,pw134] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private def box_1111111111110011 : RayRectangle := box_111111111111001.half false true

private def box_11111111111100110 : RayRectangle := box_1111111111110011.half true false

private def pw638 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (2508469/2560000:ℚ) (9682841801404,9682841801409) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (2501531/2560000:ℚ) (9640429114727,9640429114733) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (2561531/2560000:ℚ) (10009480476578,10009480476581) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (2551531/2560000:ℚ) (9947616978530,9947616978533) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw612,pw638,![pw639,pw640,pw641,pw642]⟩

private def pw643 := cornerPower qLo qHi (12573877/12800000:ℚ) (9721453038471,9721453038476) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (12576123/12800000:ℚ) (9724205450243,9724205450248) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (12776123/12800000:ℚ) (9970450393092,9970450393095) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (12826123/12800000:ℚ) (10032366158599,10032366158602) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw617,pw638,![pw643,pw644,pw645,pw646]⟩

private def pw647 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (251/256:ℚ) pw637.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw637 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100110 : CornerCheck form profiles criticalQ box_11111111111100110 :=
  cornerCheck_sharp box_11111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt145 pt141 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw280,pw112,pw112] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_11111111111100111 : RayRectangle := box_1111111111110011.half true true

private def pw648 := cornerPower qLo qHi (15758111/16000000:ℚ) (9761446126817,9761446126822) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (15741889/16000000:ℚ) (9745523944431,9745523944436) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (15991889/16000000:ℚ) (9991966422118,9991966422121) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw617,pw617,![pw648,pw649,pw650,pw650]⟩

private def pw651 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (63/64:ℚ) pw651.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw651 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100111 : CornerCheck form profiles criticalQ box_11111111111100111 :=
  cornerCheck_sharp box_11111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt144 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw280,pw112,pw112] (by decide +kernel) (gx:=gap51Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_1111111111110011 : CornerCheck form profiles criticalQ box_1111111111110011 :=
  cornerCheck_split box_1111111111110011 true check_11111111111100110 check_11111111111100111

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_split box_111111111111001 false check_1111111111110010 check_1111111111110011

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 true check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw652 := cornerPower qLo qHi (15836941/16000000:ℚ) (9838955648118,9838955648122) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (15913059/16000000:ℚ) (9914013088297,9914013088301) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (16163059/16000000:ℚ) (10162007290951,10162007290955) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw0,pw617,![pw652,pw653,pw653,pw654]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw280.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw280 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt147 pt137 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw134,pw178] (by decide +kernel) (gx:=gap54Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw655 := cornerPower qLo qHi (1592117/1600000:ℚ) (9922023483499,9922023483502) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (1582883/1600000:ℚ) (9830970076080,9830970076084) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (1607883/1600000:ℚ) (10078201572511,10078201572515) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw617,pw0,![pw655,pw656,pw657,pw656]⟩

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt138 pt147 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw134] (by decide +kernel) (gx:=gap49Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half true false

private def pw658 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (63195503/64000000:ℚ) (9801499780283,9801499780287) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (63054497/64000000:ℚ) (9766859663961,9766859663965) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (64054497/64000000:ℚ) (10013499564208,10013499564211) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (63804497/64000000:ℚ) (9951626881709,9951626881712) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw617,pw658,![pw659,pw660,pw661,pw662]⟩

private def pw663 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (7898763/8000000:ℚ) (9800172606401,9800172606406) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (7913737/8000000:ℚ) (9829635278660,9829635278664) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (7976237/8000000:ℚ) (9952961588476,9952961588480) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (8038737/8000000:ℚ) (10076854482657,10076854482660) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw663,pw617,![pw664,pw665,pw666,pw667]⟩

private def pw668 := cornerPower qLo qHi (63353163/64000000:ℚ) (9840284757910,9840284757914) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (63396837/64000000:ℚ) (9851038729234,9851038729238) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (63896837/64000000:ℚ) (9974463690376,9974463690380) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (64146837/64000000:ℚ) (10036388634833,10036388634836) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw663,pw658,![pw668,pw669,pw670,pw671]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw280.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw280 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw280.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw280 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_sharp box_11111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt150 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw112] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half true true

private def box_111111111111110010 : RayRectangle := box_11111111111111001.half false false

private def pw672 := cornerPower qLo qHi (31679281/32000000:ℚ) (9841613933960,9841613933964) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (31570719/32000000:ℚ) (9788212598970,9788212598975) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (32070719/32000000:ℚ) (10035049809717,10035049809721) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (31820719/32000000:ℚ) (9911347601173,9911347601177) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw617,pw663,![pw672,pw673,pw674,pw675]⟩

private def pw676 := cornerPower qLo qHi (63274333/64000000:ℚ) (9820885202739,9820885202743) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (63225667/64000000:ℚ) (9808915868797,9808915868801) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (63975667/64000000:ℚ) (9993974593189,9993974593193) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw658,pw658,![pw676,pw677,pw678,pw678]⟩

private def pw679 := cornerPower qLo qHi (3964837/4000000:ℚ) (9861028581715,9861028581719) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (1978519/2000000:ℚ) (9830302669009,9830302669013) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (4003913/4000000:ℚ) (10015509331319,10015509331322) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (62317/62500:ℚ) (9953632056958,9953632056961) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw658,pw663,![pw679,pw680,pw681,pw682]⟩

private def pw683 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap57Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw683.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw683 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110010 : CornerCheck form profiles criticalQ box_111111111111110010 :=
  cornerCheck_sharp box_111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw134] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private def box_111111111111110011 : RayRectangle := box_11111111111111001.half false true

private def box_1111111111111100110 : RayRectangle := box_111111111111110011.half true false

private def pw684 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (5068469/5120000:ℚ) (9840949337653,9840949337657) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (5061531/5120000:ℚ) (9819607120001,9819607120005) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (5121531/5120000:ℚ) (10004739823837,10004739823840) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (5111531/5120000:ℚ) (9973795796979,9973795796982) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw658,pw684,![pw685,pw686,pw687,pw688]⟩

private def pw689 := cornerPower qLo qHi (25373877/25600000:ℚ) (9860363501826,9860363501830) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (25376123/25600000:ℚ) (9861746896445,9861746896449) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (25576123/25600000:ℚ) (9985221162276,9985221162279) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (25626123/25600000:ℚ) (10016178254276,10016178254279) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw663,pw684,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (507/512:ℚ) pw683.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw683 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111100110 :=
  cornerCheck_sharp box_1111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt156 pt152 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw112] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_1111111111111100111 : RayRectangle := box_111111111111110011.half true true

private def pw694 := cornerPower qLo qHi (31758111/32000000:ℚ) (9880457347096,9880457347099) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (31741889/32000000:ℚ) (9872459356643,9872459356647) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (31991889/32000000:ℚ) (9995982913199,9995982913202) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw663,pw663,![pw694,pw695,pw696,pw696]⟩

private def pw697 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (127/128:ℚ) pw697.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw697 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111100111 :=
  cornerCheck_sharp box_1111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt155 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw112] (by decide +kernel) (gx:=gap57Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_111111111111110011 : CornerCheck form profiles criticalQ box_111111111111110011 :=
  cornerCheck_split box_111111111111110011 true check_1111111111111100110 check_1111111111111100111

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_split box_11111111111111001 false check_111111111111110010 check_111111111111110011

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 true check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def pw698 := cornerPower qLo qHi (31836941/32000000:ℚ) (9919357201651,9919357201654) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (31913059/32000000:ℚ) (9956972286553,9956972286556) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (32163059/32000000:ℚ) (10080883532196,10080883532200) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw0,pw663,![pw698,pw699,pw699,pw700]⟩

private def pw701 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw701.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw701 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt158 pt148 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw134,pw112] (by decide +kernel) (gx:=gap60Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw702 := cornerPower qLo qHi (3192117/3200000:ℚ) (9960983580959,9960983580962) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (3182883/3200000:ℚ) (9915352102920,9915352102923) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (3207883/3200000:ℚ) (10039072682991,10039072682994) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw663,pw0,![pw702,pw703,pw704,pw703]⟩

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt149 pt158 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw134] (by decide +kernel) (gx:=gap55Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def box_111111111111111100 : RayRectangle := box_11111111111111110.half false false

private def box_1111111111111111000 : RayRectangle := box_111111111111111100.half true false

private def pw705 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (127195503/128000000:ℚ) (9900566285670,9900566285674) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (127054497/128000000:ℚ) (9883176108608,9883176108612) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (128054497/128000000:ℚ) (10006748941936,10006748941939) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (127804497/128000000:ℚ) (9975802619552,9975802619555) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw663,pw705,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (15898763/16000000:ℚ) (9899900222828,9899900222832) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (15913737/16000000:ℚ) (9914682587266,9914682587269) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (15976237/16000000:ℚ) (9976470562543,9976470562547) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (16038737/16000000:ℚ) (10038400096113,10038400096116) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw710,pw663,![pw711,pw712,pw713,pw714]⟩

private def pw715 := cornerPower qLo qHi (127353163/128000000:ℚ) (9920023747318,9920023747322) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (127396837/128000000:ℚ) (9925416226707,9925416226711) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (127896837/128000000:ℚ) (9987228832942,9987228832945) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (128146837/128000000:ℚ) (10018188219780,10018188219783) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw710,pw705,![pw715,pw716,pw717,pw718]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw701.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw701 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (509/512:ℚ) pw701.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw701 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111000 : CornerCheck form profiles criticalQ box_1111111111111111000 :=
  cornerCheck_sharp box_1111111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt161 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw112] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_1111111111111111001 : RayRectangle := box_111111111111111100.half true true

private def box_11111111111111110010 : RayRectangle := box_1111111111111111001.half false false

private def pw719 := cornerPower qLo qHi (63679281/64000000:ℚ) (9920690309516,9920690309519) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (63570719/64000000:ℚ) (9893897151121,9893897151125) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (64070719/64000000:ℚ) (10017519247284,10017519247287) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (63820719/64000000:ℚ) (9955637381302,9955637381305) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw663,pw710,![pw719,pw720,pw721,pw722]⟩

private def pw723 := cornerPower qLo qHi (127274333/128000000:ℚ) (9910293254092,9910293254096) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (127225667/128000000:ℚ) (9904287856794,9904287856798) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (127975667/128000000:ℚ) (9996987129052,9996987129055) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw705,pw705,![pw723,pw724,pw725,pw725]⟩

private def pw726 := cornerPower qLo qHi (7964837/8000000:ℚ) (9930424567955,9930424567959) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (3978519/4000000:ℚ) (9915017343007,9915017343011) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (8003913/8000000:ℚ) (10007753556819,10007753556822) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (124817/125000:ℚ) (9976806086717,9976806086721) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw705,pw710,![pw726,pw727,pw728,pw729]⟩

private def pw730 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap63Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (255/256:ℚ) pw730.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw730 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110010 : CornerCheck form profiles criticalQ box_11111111111111110010 :=
  cornerCheck_sharp box_11111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt164 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw134] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private def box_11111111111111110011 : RayRectangle := box_1111111111111111001.half false true

private def box_111111111111111100110 : RayRectangle := box_11111111111111110011.half true false

private def pw731 := cornerPower qLo qHi (1019/1024:ℚ) (9922719851816,9922719851820) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (10188469/10240000:ℚ) (9920357026351,9920357026354) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (10181531/10240000:ℚ) (9909652063958,9909652063962) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (10241531/10240000:ℚ) (10002369808298,10002369808301) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (10231531/10240000:ℚ) (9986894726508,9986894726511) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw705,pw731,![pw732,pw733,pw734,pw735]⟩

private def pw736 := cornerPower qLo qHi (50973877/51200000:ℚ) (9930091164133,9930091164136) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (50976123/51200000:ℚ) (9930784653664,9930784653667) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (51176123/51200000:ℚ) (9992609572766,9992609572769) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (51226123/51200000:ℚ) (10008087920626,10008087920629) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw710,pw731,![pw736,pw737,pw738,pw739]⟩

private def pw740 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (1019/1024:ℚ) pw730.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((1019/1024:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw730 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100110 : CornerCheck form profiles criticalQ box_111111111111111100110 :=
  cornerCheck_sharp box_111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt167 pt163 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw112] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_111111111111111100111 : RayRectangle := box_11111111111111110011.half true true

private def pw741 := cornerPower qLo qHi (63758111/64000000:ℚ) (9940162349326,9940162349329) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (63741889/64000000:ℚ) (9936154151908,9936154151911) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (63991889/64000000:ℚ) (9997991382138,9997991382141) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw710,pw710,![pw741,pw742,pw743,pw743]⟩

private def pw744 := cornerPower (2-qHi) (2-qLo) (1024/1019:ℚ) (10020335790094,10020335790098) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (255/256:ℚ) pw744.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw744 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100111 : CornerCheck form profiles criticalQ box_111111111111111100111 :=
  cornerCheck_sharp box_111111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt166 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw112] (by decide +kernel) (gx:=gap63Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_11111111111111110011 : CornerCheck form profiles criticalQ box_11111111111111110011 :=
  cornerCheck_split box_11111111111111110011 true check_111111111111111100110 check_111111111111111100111

private theorem check_1111111111111111001 : CornerCheck form profiles criticalQ box_1111111111111111001 :=
  cornerCheck_split box_1111111111111111001 false check_11111111111111110010 check_11111111111111110011

private theorem check_111111111111111100 : CornerCheck form profiles criticalQ box_111111111111111100 :=
  cornerCheck_split box_111111111111111100 true check_1111111111111111000 check_1111111111111111001

private def box_111111111111111101 : RayRectangle := box_11111111111111110.half false true

private def pw745 := cornerPower qLo qHi (63836941/64000000:ℚ) (9959648477244,9959648477248) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (63913059/64000000:ℚ) (9978477583716,9978477583720) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (64163059/64000000:ℚ) (10040411706158,10040411706161) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw0,pw710,![pw745,pw746,pw746,pw747]⟩

private def pw748 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap66Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw748.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw748 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111101 : CornerCheck form profiles criticalQ box_111111111111111101 :=
  cornerCheck_sharp box_111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt169 pt159 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw134,pw112] (by decide +kernel) (gx:=gap66Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_split box_11111111111111110 false check_111111111111111100 check_111111111111111101

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw749 := cornerPower qLo qHi (6392117/6400000:ℚ) (9980484753888,9980484753891) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (6382883/6400000:ℚ) (9957642854733,9957642854736) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (6407883/6400000:ℚ) (10019529312094,10019529312097) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw710,pw0,![pw749,pw750,pw751,pw750]⟩

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt160 pt169 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw112,pw134] (by decide +kernel) (gx:=gap61Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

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
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (311/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (303/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(878757/6250000:ℚ), (1031109/2500000:ℚ), (5586941/12500000:ℚ)], ![(753757/6250000:ℚ), (1031109/2500000:ℚ), (5836941/12500000:ℚ)], ![(2749403/25000000:ℚ), (2215343/5000000:ℚ), (5586941/12500000:ℚ)], ![(2749403/25000000:ℚ), (2115343/5000000:ℚ), (5836941/12500000:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)], ![(97/800:ℚ), (327/800:ℚ), (47/100:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)]]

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

end HlawkaHalfThinBandBox11000Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (311/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (303/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(878757/6250000:ℚ), (1031109/2500000:ℚ), (5586941/12500000:ℚ)], ![(753757/6250000:ℚ), (1031109/2500000:ℚ), (5836941/12500000:ℚ)], ![(2749403/25000000:ℚ), (2215343/5000000:ℚ), (5586941/12500000:ℚ)], ![(2749403/25000000:ℚ), (2115343/5000000:ℚ), (5836941/12500000:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)], ![(97/800:ℚ), (327/800:ℚ), (47/100:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfThinBandBox11000Chart0.center x y,?_⟩
  intro j
  have H := HlawkaHalfThinBandBox11000Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

