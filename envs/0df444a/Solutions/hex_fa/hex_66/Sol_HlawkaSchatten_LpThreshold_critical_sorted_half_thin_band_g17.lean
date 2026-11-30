-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:07:34.444906+00:00
-- url     : https://prove2.me/submissions/c17f0f57-b646-43df-9fe9-bd594416b852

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

namespace HlawkaHalfThinBandBox00110Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(97401/100000:ℚ), (751179/1000000:ℚ), (-725189/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)] ![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)] ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)] ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)] ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]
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

private def pw1 := cornerPower qLo qHi (725189/1000000:ℚ) (6009251734509,6009251734533) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2725189/1000000:ℚ) (48987731313384,48987731313910) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3149577/4000000:ℚ) (6846499669567,6846499669588) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1149577/4000000:ℚ) (1385823926511,1385823926532) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (9149577/4000000:ℚ) (37114366298176,37114366298507) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (751179/1000000:ℚ) (6354157993632,6354157993654) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1248821/1000000:ℚ) (14221623840964,14221623841000) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (3253537/4000000:ℚ) (7208122211069,7208122211088) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1253537/4000000:ℚ) (1589648867024,1589648867047) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (4746463/4000000:ℚ) (13115315286838,13115315286865) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw13 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw13.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw14 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/175:ℚ) (6586997780893,6586997780967) (by decide +kernel)

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_sharp box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw15,pw16,pw17] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def pw18 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (1699199/2000000:ℚ) (7723377057389,7723377057405) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (300801/2000000:ℚ) (496559118531,496559118544) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3699199/2000000:ℚ) (26503799546268,26503799546445) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw19,pw20,pw19,pw21]⟩

private def pw22 := cornerPower qLo qHi (3201557/4000000:ℚ) (7026452304894,7026452304914) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1201557/4000000:ℚ) (1486446693047,1486446693070) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (798443/4000000:ℚ) (777710148139,777710148155) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (5201557/4000000:ℚ) (15163589354753,15163589354798) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw18,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1725189/2000000:ℚ) (7911448447188,7911448447203) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (274811/2000000:ℚ) (430297526236,430297526248) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw18,pw18,![pw26,pw27,pw27,pw26]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/147:ℚ) (7081323792431,7081323792497) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half false true

private def pw32 := cornerPower qLo qHi (1751179/2000000:ℚ) (8101184579394,8101184579408) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (248821/2000000:ℚ) (367605790267,367605790278) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (2248821/2000000:ℚ) (12042427627011,12042427627029) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw32,pw33,pw34,pw33]⟩

private def gap4Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_sharp box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw37,pw38] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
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

private def pw39 := cornerPower qLo qHi (7045617/8000000:ℚ) (8176286558095,8176286558110) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (2954383/8000000:ℚ) (2062094029357,2062094029382) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (13045617/8000000:ℚ) (21707301380618,21707301380734) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw39,pw40,pw39,pw41]⟩

private def pw42 := cornerPower qLo qHi (856097/1000000:ℚ) (7817204007174,7817204007190) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (143903/1000000:ℚ) (462990714096,462990714109) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (356097/1000000:ℚ) (1946491873866,1946491873891) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (1356097/1000000:ℚ) (16206001926401,16206001926457) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw18,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (7097597/8000000:ℚ) (8272100235116,8272100235130) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2902403/8000000:ℚ) (2004886815675,2004886815700) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (3097597/8000000:ℚ) (2222758670774,2222758670799) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (9097597/8000000:ℚ) (12260243281794,12260243281813) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap5Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/119:ℚ) (7730411260646,7730411260700) (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_sharp box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw51,pw35,pw52] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw53 := cornerPower qLo qHi (7149577/8000000:ℚ) (8368325264336,8368325264349) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2850423/8000000:ℚ) (1948275814136,1948275814160) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (850423/8000000:ℚ) (286490579070,286490579080) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (5149577/8000000:ℚ) (4974706484859,4974706484885) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw18,pw12,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (64/87:ℚ) (8803577651100,8803577651132) (by decide +kernel)

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_sharp box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw51,pw58,pw59] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw60 := cornerPower qLo qHi (3647219/4000000:ℚ) (8638651148191,8638651148203) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (2352781/4000000:ℚ) (4312213361465,4312213361492) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (5647219/4000000:ℚ) (17273772119415,17273772119482) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw60,pw61,pw60,pw62]⟩

private def pw63 := cornerPower qLo qHi (3673209/4000000:ℚ) (8736422742831,8736422742842) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (2326791/4000000:ℚ) (4236958178416,4236958178444) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (1673209/4000000:ℚ) (2512326977251,2512326977277) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw63,pw64,pw65,pw63]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw66.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (64/105:ℚ) (8142599372157,8142599372203) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw67,pw69] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw70 := cornerPower qLo qHi (7123587/8000000:ℚ) (8320161408747,8320161408760) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2876413/8000000:ℚ) (1976506510516,1976506510541) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (1123587/8000000:ℚ) (445498213405,445498213417) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw70,pw71,pw72,pw70]⟩

private def pw73 := cornerPower qLo qHi (921551/1000000:ℚ) (8785460681238,8785460681249) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (578449/1000000:ℚ) (4199514239273,4199514239301) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (171551/1000000:ℚ) (611704981507,611704981522) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (671551/1000000:ℚ) (5320184574447,5320184574472) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw73,pw74,pw75,pw76]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw66.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw77,pw78] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw79 := cornerPower qLo qHi (3699199/4000000:ℚ) (8834599848810,8834599848820) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2300801/4000000:ℚ) (4162193114500,4162193114527) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (300801/4000000:ℚ) (165519706176,165519706184) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1699199/4000000:ℚ) (2574459019128,2574459019154) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw18,pw3,![pw79,pw80,pw81,pw82]⟩

private def gap8Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw83 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_sharp box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt11 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw68,pw84,pw35] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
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

private def pw85 := cornerPower qLo qHi (217273/250000:ℚ) (8006109069335,8006109069350) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (32727/250000:ℚ) (398496508680,398496508691) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (157727/250000:ℚ) (4818963818672,4818963818699) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (92273/250000:ℚ) (2060272301765,2060272301790) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw18,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (7201557/8000000:ℚ) (8464960401846,8464960401859) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (2798443/8000000:ℚ) (1892265513727,1892265513751) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4798443/8000000:ℚ) (4447897129425,4447897129453) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1201557/8000000:ℚ) (495482231015,495482231028) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw89,pw90,pw91,pw92]⟩

private def gap9Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_sharp box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw93,pw94,pw28] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10101 : RayRectangle := box_1010.half false true

private def pw95 := cornerPower qLo qHi (7253537/8000000:ℚ) (8562004416469,8562004416481) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2746463/8000000:ℚ) (1836860520805,1836860520829) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (8746463/8000000:ℚ) (11518750518741,11518750518755) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw95,pw96,pw97,pw96]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw13.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_sharp box_10101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt7 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw93,pw98,pw51] (by decide +kernel) (gx:=gap10Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half false false

private def pw99 := cornerPower qLo qHi (7175567/8000000:ℚ) (8416591646799,8416591646812) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2824433/8000000:ℚ) (1920195291205,1920195291229) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3175567/8000000:ℚ) (2312086867674,2312086867700) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw99,pw100,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (1856097/2000000:ℚ) (8883840097804,8883840097814) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1143903/2000000:ℚ) (4124995091518,4124995091546) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (643903/2000000:ℚ) (1659076169431,1659076169454) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (356097/2000000:ℚ) (648830624621,648830624636) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_sharp box_101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt16 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw106,pw93,pw107] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half false true

private def pw108 := cornerPower qLo qHi (3725189/4000000:ℚ) (8933181281208,8933181281218) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2274811/4000000:ℚ) (4087920460058,4087920460085) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (274811/4000000:ℚ) (143432508744,143432508751) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw108,pw109,pw109,pw110]⟩

private def pw111 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_sharp box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw106,pw111,pw112] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def pw113 := cornerPower qLo qHi (3751179/4000000:ℚ) (9032165866827,9032165866837) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (2248821/4000000:ℚ) (4014142542340,4014142542367) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (4248821/4000000:ℚ) (11003716693426,11003716693436) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw113,pw114,pw115,pw114]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw106,pw117,pw118] (by decide +kernel) (gx:=gap10Cap) (gy:=gap6Cap)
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

private def pw119 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (7543259/8000000:ℚ) (9110335570218,9110335570227) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (6456741/8000000:ℚ) (7119951672075,7119951672094) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (9543259/8000000:ℚ) (13225703557530,13225703557558) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw119,![pw120,pw121,pw120,pw122]⟩

private def pw123 := cornerPower qLo qHi (7595239/8000000:ℚ) (9210037649341,9210037649349) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (6404761/8000000:ℚ) (7029317077332,7029317077352) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (3595239/8000000:ℚ) (2814776430808,2814776430835) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (5595239/8000000:ℚ) (5674149064914,5674149064938) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw119,![pw123,pw124,pw125,pw126]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw13.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw128 := cornerPower (2-qHi) (2-qLo) (64/91:ℚ) (8640856229289,8640856229325) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt24 pt13 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw127,pw116,pw128] (by decide +kernel) (gx:=gap1Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw129 := cornerPower qLo qHi (97401/100000:ℚ) (9591210945306,9591210945312) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (102599/100000:ℚ) (10415051932468,10415051932474) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw129,pw130,pw129,pw129]⟩

private def pw131 := cornerPower qLo qHi (392203/400000:ℚ) (9692817343661,9692817343666) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (407797/400000:ℚ) (10310705474120,10310705474125) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (192203/400000:ℚ) (3129728802364,3129728802392) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw131,pw132,pw133,pw133]⟩

private def pw134 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw134.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw136,pw135,pw137] (by decide +kernel) (gx:=gap1Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw138 := cornerPower qLo qHi (7621229/8000000:ℚ) (9260038738781,9260038738788) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (6378771/8000000:ℚ) (6984160664859,6984160664879) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1621229/8000000:ℚ) (796584191113,796584191130) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3621229/8000000:ℚ) (2847095420576,2847095420603) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw12,pw119,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt25 pt15 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw127,pw142,pw67] (by decide +kernel) (gx:=gap7Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw143 := cornerPower qLo qHi (7385403/8000000:ℚ) (8810017620629,8810017620640) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4614597/8000000:ℚ) (4180838307180,4180838307208) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (385403/8000000:ℚ) (81719778875,81719778880) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (4385403/8000000:ℚ) (3856534610434,3856534610461) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw50,pw3,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (477139/500000:ℚ) (9285076733882,9285076733890) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (397861/500000:ℚ) (6961622758979,6961622758999) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (39639/500000:ℚ) (179969241920,179969241928) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (164639/500000:ℚ) (1719313188963,1719313188986) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw50,pw119,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw152 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw152.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw155 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_sharp box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw127,pw154,pw155] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw156 := cornerPower qLo qHi (7647219/8000000:ℚ) (9310139672366,9310139672373) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (6352781/8000000:ℚ) (6939111750323,6939111750343) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (352781/8000000:ℚ) (71031162985,71031162990) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1647219/8000000:ℚ) (816918980255,816918980271) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw18,pw119,![pw156,pw157,pw158,pw159]⟩

private def gap14Cap : ℚ := 4*(pw151.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw151 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_sharp box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt16 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw160,pw161,pw118] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw162 := cornerPower qLo qHi (157401/160000:ℚ) (9743768596373,9743768596378) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (162599/160000:ℚ) (10258677790960,10258677790965) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (37401/160000:ℚ) (998880173256,998880173274) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw162,pw163,pw164,pw164]⟩

private def pw165 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def pw166 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw136,pw165,pw166] (by decide +kernel) (gx:=gap7Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw167 := cornerPower qLo qHi (1576609/1600000:ℚ) (9769281176792,9769281176797) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1623391/1600000:ℚ) (10232700392084,10232700392089) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (176609/1600000:ℚ) (304103246250,304103246260) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw167,pw168,pw169,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw171 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt32 pt30 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw136,pw171,pw142] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw172 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (15517269/16000000:ℚ) (9526043477841,9526043477847) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (14482731/16000000:ℚ) (8539244248428,8539244248440) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1517269/16000000:ℚ) (239052003606,239052003615) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (3517269/16000000:ℚ) (906213129287,906213129305) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw50,pw172,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (15281443/16000000:ℚ) (9297605086302,9297605086310) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (12718557/16000000:ℚ) (6950363891073,6950363891093) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (281443/16000000:ℚ) (16550819184,16550819187) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (4281443/16000000:ℚ) (1237547026118,1237547026138) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw151,pw119,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (1941283/2000000:ℚ) (9538690809176,9538690809182) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1808717/2000000:ℚ) (8527103366284,8527103366296) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (66283/2000000:ℚ) (45169507987,45169507991) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (316283/2000000:ℚ) (537672362680,537672362694) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw151,pw172,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw186 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw186.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw134.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw188 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_sharp box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw57,pw187,pw188] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw189 := cornerPower qLo qHi (15543259/16000000:ℚ) (9551344332507,9551344332513) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (14456741/16000000:ℚ) (8514968860605,8514968860617) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (456741/16000000:ℚ) (35653706964,35653706968) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (1543259/16000000:ℚ) (245574598072,245574598081) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw18,pw172,![pw189,pw190,pw191,pw192]⟩

private def gap17Cap : ℚ := 4*(pw185.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw185 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw193 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def pw194 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_sharp box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw57,pw193,pw194] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw195 := cornerPower qLo qHi (197401/200000:ℚ) (9794818370761,9794818370765) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (202599/200000:ℚ) (10206747309852,10206747309856) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2599/200000:ℚ) (10242503991,10242503994) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw18,pw0,![pw195,pw196,pw197,pw197]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw28.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_sharp box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw152,pw171] (by decide +kernel) (gx:=gap14Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw199 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (15045617/16000000:ℚ) (9071219642122,9071219642131) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (10954383/16000000:ℚ) (5485583780779,5485583780805) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (954383/16000000:ℚ) (114650568573,114650568579) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (5045617/16000000:ℚ) (1605490566546,1605490566569) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw18,pw199,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (7411393/8000000:ℚ) (8859207347334,8859207347345) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (4588607/8000000:ℚ) (4143578697231,4143578697259) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1588607/8000000:ℚ) (771329258892,771329258908) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (2411393/8000000:ℚ) (1494571424589,1494571424611) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw50,pw3,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (15071607/16000000:ℚ) (9096068147132,9096068147140) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (10928393/16000000:ℚ) (5464969953726,5464969953751) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (2928393/16000000:ℚ) (677805390704,677805390719) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (3071607/16000000:ℚ) (731090698259,731090698275) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw50,pw199,![pw208,pw209,pw210,pw211]⟩

private def gap19Cap : ℚ := 4*(pw151.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw151 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw13.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw212 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw213 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_sharp box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw212,pw154,pw213] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw214 := cornerPower qLo qHi (3764653/4000000:ℚ) (9083640758745,9083640758754) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2735347/4000000:ℚ) (5475273286860,5475273286886) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (485347/4000000:ℚ) (353315131438,353315131449) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1014653/4000000:ℚ) (1137026431645,1137026431665) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw151,pw199,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (15307433/16000000:ℚ) (9322680489874,9322680489882) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (12692567/16000000:ℚ) (6927866339583,6927866339603) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (1692567/16000000:ℚ) (284283473667,284283473677) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (2307433/16000000:ℚ) (464580510282,464580510295) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw151,pw119,![pw218,pw219,pw220,pw221]⟩

private def gap21Cap : ℚ := 4*(pw185.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw185 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw222 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw222.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw222 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111000010 : CornerCheck form profiles criticalQ box_111000010 :=
  cornerCheck_sharp box_111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt31 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw160,pw152,pw36] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw223 := cornerPower qLo qHi (3830107/4000000:ℚ) (9335227536632,9335227536639) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3169893/4000000:ℚ) (6916627661712,6916627661732) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (669893/4000000:ℚ) (588820114160,588820114175) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (330107/4000000:ℚ) (191797655288,191797655296) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw50,pw119,![pw223,pw224,pw225,pw226]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw186.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw228 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_111000011 : CornerCheck form profiles criticalQ box_111000011 :=
  cornerCheck_sharp box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw160,pw227,pw228] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw229 := cornerPower qLo qHi (7673209/8000000:ℚ) (9360340309121,9360340309128) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (6326791/8000000:ℚ) (6894170516035,6894170516055) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2326791/8000000:ℚ) (1412319392804,1412319392826) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (326791/8000000:ℚ) (62917656603,62917656608) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw12,pw119,![pw229,pw230,pw231,pw232]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw152.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt44 pt21 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw160,pw36,pw29] (by decide +kernel) (gx:=gap24Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw233 := cornerPower qLo qHi (7778127/8000000:ℚ) (9564004045686,9564004045692) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (7221873/8000000:ℚ) (8502840733767,8502840733779) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (721873/8000000:ℚ) (220954020691,220954020700) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (278127/8000000:ℚ) (48728435864,48728435868) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw151,pw172,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_sharp box_111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt37 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw57,pw187,pw237] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw238 := cornerPower qLo qHi (15569249/16000000:ℚ) (9576669946566,9576669946571) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (14430751/16000000:ℚ) (8490718988153,8490718988166) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (2430751/16000000:ℚ) (504544139453,504544139466) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (430751/16000000:ℚ) (32492069528,32492069533) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw50,pw172,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_sharp box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt46 pt44 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw57,pw84,pw242] (by decide +kernel) (gx:=gap23Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def pw243 := cornerPower qLo qHi (632203/640000:ℚ) (9807596192568,9807596192572) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (647797/640000:ℚ) (10193779892530,10193779892534) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (47797/640000:ℚ) (163718217327,163718217334) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw151,pw0,![pw243,pw244,pw245,pw245]⟩

private theorem check_111001010 : CornerCheck form profiles criticalQ box_111001010 :=
  cornerCheck_sharp box_111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw161,pw187] (by decide +kernel) (gx:=gap21Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111001011 : RayRectangle := box_11100101.half false true

private def pw246 := cornerPower qLo qHi (1581807/1600000:ℚ) (9820380161458,9820380161462) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (1618193/1600000:ℚ) (10180818560438,10180818560442) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (218193/1600000:ℚ) (425172301848,425172301860) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw246,pw247,pw248,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_111001011 : CornerCheck form profiles criticalQ box_111001011 :=
  cornerCheck_sharp box_111001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw242,pw249] (by decide +kernel) (gx:=gap23Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw250 := cornerPower qLo qHi (15595239/16000000:ℚ) (9602020302853,9602020302859) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (14404761/16000000:ℚ) (8466494650137,8466494650149) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4404761/16000000:ℚ) (1294516997747,1294516997768) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (2404761/16000000:ℚ) (496020566913,496020566926) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw12,pw172,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_11100110 : CornerCheck form profiles criticalQ box_11100110 :=
  cornerCheck_sharp box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt47 pt45 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw57,pw254,pw242] (by decide +kernel) (gx:=gap24Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw255 := cornerPower qLo qHi (792203/800000:ℚ) (9845966532102,9845966532106) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (807797/800000:ℚ) (10154914160056,10154914160060) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (207797/800000:ℚ) (1180545072280,1180545072300) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw255,pw256,pw257,pw257]⟩

private theorem check_11100111 : CornerCheck form profiles criticalQ box_11100111 :=
  cornerCheck_sharp box_11100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw194,pw228] (by decide +kernel) (gx:=gap24Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw258 := cornerPower qLo qHi (7699199/8000000:ℚ) (9410640508745,9410640508751) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (6300801/8000000:ℚ) (6849337145363,6849337145384) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (4300801/8000000:ℚ) (3739281792150,3739281792177) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2300801/8000000:ℚ) (1387397704832,1387397704853) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw119,![pw258,pw259,pw260,pw261]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt45 pt22 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw160,pw106,pw254] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw262 := cornerPower qLo qHi (15647219/16000000:ℚ) (9652795173669,9652795173674) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (14352781/16000000:ℚ) (8418122653901,8418122653913) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (8352781/16000000:ℚ) (3569297094771,3569297094798) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (6352781/16000000:ℚ) (2313037250106,2313037250132) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw172,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_sharp box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt50 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw57,pw266,pw112] (by decide +kernel) (gx:=gap6Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw267 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (15621229/16000000:ℚ) (9627395384248,9627395384253) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (14378771/16000000:ℚ) (8442295865666,8442295865678) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (6378771/16000000:ℚ) (2328053554951,2328053554977) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (4378771/16000000:ℚ) (1282431628412,1282431628433) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw267,pw172,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (317401/320000:ℚ) (9871577465951,9871577465955) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (322599/320000:ℚ) (10129034124955,10129034124959) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (122599/320000:ℚ) (2185771150392,2185771150418) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw267,pw0,![pw272,pw273,pw274,pw274]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw66.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_sharp box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw112,pw58] (by decide +kernel) (gx:=gap25Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw275 := cornerPower qLo qHi (397401/400000:ℚ) (9897212946302,9897212946306) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (402599/400000:ℚ) (10103178471422,10103178471426) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (202599/400000:ℚ) (3402249103282,3402249103310) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw275,pw276,pw277,pw277]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw51.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw278 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw279 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_sharp box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt53 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw278,pw279] (by decide +kernel) (gx:=gap26Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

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

private def pw280 := cornerPower qLo qHi (7751179/8000000:ℚ) (9511539038749,9511539038756) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (6248821/8000000:ℚ) (6759994733706,6759994733727) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (8248821/8000000:ℚ) (10497430325727,10497430325734) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw119,![pw280,pw281,pw282,pw281]⟩

private def pw283 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw284 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt52 pt23 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw160,pw283,pw284] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw285 := cornerPower qLo qHi (7725189/8000000:ℚ) (9461040131609,9461040131615) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (6274811/8000000:ℚ) (6804611822748,6804611822768) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (4274811/8000000:ℚ) (3703530216507,3703530216535) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw119,pw119,![pw285,pw286,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (15699199/16000000:ℚ) (9703668808462,9703668808467) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (14300801/16000000:ℚ) (8369853025372,8369853025386) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (12300801/16000000:ℚ) (6592020309398,6592020309420) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (10300801/16000000:ℚ) (4975967437607,4975967437634) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw119,pw172,![pw288,pw289,pw290,pw291]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw57,pw160,pw107] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def pw292 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (31543259/32000000:ℚ) (9774722102452,9774722102457) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (30456741/32000000:ℚ) (9246477689692,9246477689699) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (16456741/32000000:ℚ) (3485403729241,3485403729269) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (14456741/32000000:ℚ) (2838322953533,2838322953560) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw292,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (31647219/32000000:ℚ) (9825831571433,9825831571437) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (30352781/32000000:ℚ) (9196503684152,9196503684160) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (24352781/32000000:ℚ) (6486661041279,6486661041301) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (22352781/32000000:ℚ) (5662831706776,5662831706801) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw119,pw292,![pw297,pw298,pw299,pw300]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw28.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_sharp box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw116,pw284,pw166] (by decide +kernel) (gx:=gap11Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half true true

private def box_111110110 : RayRectangle := box_11111011.half false false

private def pw301 := cornerPower qLo qHi (31595239/32000000:ℚ) (9800264540368,9800264540373) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (30404761/32000000:ℚ) (9221478192764,9221478192772) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (20404761/32000000:ℚ) (4900823470674,4900823470701) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (18404761/32000000:ℚ) (4161602839477,4161602839505) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw199,pw292,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (1592203/1600000:ℚ) (9922872956489,9922872956493) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (1607797/1600000:ℚ) (10077347215780,10077347215784) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (1007797/1600000:ℚ) (4806441462106,4806441462132) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw199,pw0,![pw305,pw306,pw307,pw307]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw83.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_sharp box_111110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt56 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw94,pw94] (by decide +kernel) (gx:=gap20Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half false true

private def pw308 := cornerPower qLo qHi (797401/800000:ℚ) (9948557479887,9948557479890) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (802599/800000:ℚ) (10051540374390,10051540374393) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (602599/800000:ℚ) (6381929610841,6381929610863) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw119,pw0,![pw308,pw309,pw310,pw310]⟩

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_sharp box_111110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt61 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw15,pw15] (by decide +kernel) (gx:=gap22Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 false check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw311 := cornerPower qLo qHi (15751179/16000000:ℚ) (9754641071380,9754641071385) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (14248821/16000000:ℚ) (8321685918817,8321685918830) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (16248821/16000000:ℚ) (10247601190092,10247601190097) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw172,![pw311,pw312,pw313,pw312]⟩

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_sharp box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt57 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw57,pw136,pw35] (by decide +kernel) (gx:=gap12Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw314 := cornerPower qLo qHi (31751179/32000000:ℚ) (9877039345955,9877039345959) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (30248821/32000000:ℚ) (9146629702927,9146629702935) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (32248821/32000000:ℚ) (10123521214434,10123521214437) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw292,![pw314,pw315,pw316,pw315]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw116,pw198,pw116] (by decide +kernel) (gx:=gap12Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw317 := cornerPower qLo qHi (31699199/32000000:ℚ) (9851423178873,9851423178877) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (30300801/32000000:ℚ) (9171554181608,9171554181616) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (28300801/32000000:ℚ) (8230766251885,8230766251899) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (26300801/32000000:ℚ) (7328098604231,7328098604249) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw172,pw292,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (1597401/1600000:ℚ) (9974266499906,9974266499910) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1602599/1600000:ℚ) (10025757963651,10025757963654) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1402599/1600000:ℚ) (8116365739128,8116365739142) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw172,pw0,![pw321,pw322,pw323,pw323]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt64 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw35,pw35] (by decide +kernel) (gx:=gap16Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw324 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (63647219/64000000:ℚ) (9912774608564,9912774608568) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (62352781/64000000:ℚ) (9595147464470,9595147464476) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (56352781/64000000:ℚ) (8173492125448,8173492125462) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (54352781/64000000:ℚ) (7718517755689,7718517755706) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw172,pw324,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (63751179/64000000:ℚ) (9938449489707,9938449489710) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (62248821/64000000:ℚ) (9569803812072,9569803812078) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (64248821/64000000:ℚ) (10061690650077,10061690650081) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw324,![pw329,pw330,pw331,pw330]⟩

private def pw332 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw83.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw135,pw198,pw135] (by decide +kernel) (gx:=gap18Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw333 := cornerPower qLo qHi (63699199/64000000:ℚ) (9925608985205,9925608985209) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (62300801/64000000:ℚ) (9582472545983,9582472545989) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (60300801/64000000:ℚ) (9099505553298,9099505553307) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (58300801/64000000:ℚ) (8625819715691,8625819715703) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw292,pw324,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (3197401/3200000:ℚ) (9987130190976,9987130190979) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (3202599/3200000:ℚ) (10012875924910,10012875924913) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3002599/3200000:ℚ) (9040065939273,9040065939282) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw292,pw0,![pw337,pw338,pw339,pw339]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw153.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt68 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw116,pw116] (by decide +kernel) (gx:=gap27Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw340 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (127647219/128000000:ℚ) (9956352050550,9956352050553) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (126352781/128000000:ℚ) (9796801873122,9796801873126) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (120352781/128000000:ℚ) (9069767775168,9069767775177) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (118352781/128000000:ℚ) (8832046457783,8832046457793) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw292,pw340,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (127751179/128000000:ℚ) (9969207213236,9969207213240) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (126248821/128000000:ℚ) (9784029245627,9784029245631) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (128248821/128000000:ℚ) (10030827821688,10030827821691) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw340,![pw345,pw346,pw347,pw346]⟩

private def pw348 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw153.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt73 pt70 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw198,pw170] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def pw349 := cornerPower qLo qHi (127699199/128000000:ℚ) (9962778866660,9962778866663) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (126300801/128000000:ℚ) (9790414790636,9790414790641) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (124300801/128000000:ℚ) (9545833397869,9545833397875) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (122300801/128000000:ℚ) (9303543286916,9303543286924) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw324,pw340,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower qLo qHi (6397401/6400000:ℚ) (9993564330872,9993564330875) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (6402599/6400000:ℚ) (10006437198097,10006437198100) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (6202599/6400000:ℚ) (9515564853871,9515564853878) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw324,pw0,![pw353,pw354,pw355,pw355]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw135.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt72 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw135,pw135] (by decide +kernel) (gx:=gap29Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw356 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (255647219/256000000:ℚ) (9978167216894,9978167216897) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (254352781/256000000:ℚ) (9898208492631,9898208492634) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (248352781/256000000:ℚ) (9530694691034,9530694691040) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (246352781/256000000:ℚ) (9409333664549,9409333664555) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw324,pw356,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (255751179/256000000:ℚ) (9984599225484,9984599225487) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (254248821/256000000:ℚ) (9891797084170,9891797084173) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (256248821/256000000:ℚ) (10015409533243,10015409533246) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw356,![pw361,pw362,pw363,pw362]⟩

private def pw364 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw135.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw198,pw170] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw365 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (511543259/512000000:ℚ) (9985864678636,9985864678639) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (510456741/512000000:ℚ) (9952268547524,9952268547527) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (496456741/512000000:ℚ) (9523128663513,9523128663519) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (494456741/512000000:ℚ) (9462394238929,9462394238935) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw324,pw365,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (511751179/512000000:ℚ) (9992298517679,9992298517682) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (510248821/512000000:ℚ) (9945844235062,9945844235066) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (512248821/512000000:ℚ) (10007703672000,10007703672003) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw365,![pw370,pw371,pw372,pw371]⟩

private def pw373 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw374 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw374.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw374 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw198,pw170] (by decide +kernel) (gx:=gap30Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw375 := cornerPower qLo qHi (511647219/512000000:ℚ) (9989081406981,9989081406985) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (510352781/512000000:ℚ) (9949056199916,9949056199919) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (504352781/512000000:ℚ) (9764306703068,9764306703073) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (502352781/512000000:ℚ) (9703007941080,9703007941085) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw340,pw365,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (12797401/12800000:ℚ) (9996781974298,9996781974301) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (12802599/12800000:ℚ) (10003218407942,10003218407945) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (12602599/12800000:ℚ) (9756672734983,9756672734987) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw340,pw0,![pw379,pw380,pw381,pw381]⟩

private def pw382 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw382.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw382 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt76 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw170,pw170] (by decide +kernel) (gx:=gap31Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw383 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (1023543259/1024000000:ℚ) (9992931416879,9992931416882) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1022456741/1024000000:ℚ) (9976123737982,9976123737985) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1008456741/1024000000:ℚ) (9760489443572,9760489443577) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (1006456741/1024000000:ℚ) (9729826682989,9729826682994) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw340,pw383,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower qLo qHi (1023751179/1024000000:ℚ) (9996148985101,9996148985104) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (1022248821/1024000000:ℚ) (9972908550438,9972908550442) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (1024248821/1024000000:ℚ) (10003851562317,10003851562320) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw383,![pw388,pw389,pw390,pw389]⟩

private def pw391 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw382.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw382 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt80 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw198,pw170] (by decide +kernel) (gx:=gap32Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw392 := cornerPower qLo qHi (1023647219/1024000000:ℚ) (9994540153203,9994540153206) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (1022352781/1024000000:ℚ) (9974516096398,9974516096401) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (1016352781/1024000000:ℚ) (9881894007350,9881894007353) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (1014352781/1024000000:ℚ) (9851090894982,9851090894986) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw356,pw383,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (25597401/25600000:ℚ) (9998390939366,9998390939369) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (25602599/25600000:ℚ) (10001609156192,10001609156195) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (25402599/25600000:ℚ) (9878059843796,9878059843800) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw356,pw0,![pw396,pw397,pw398,pw398]⟩

private def pw399 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw399.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw399 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt82 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw170,pw170] (by decide +kernel) (gx:=gap33Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def pw400 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (2047543259/2048000000:ℚ) (9996465477850,9996465477853) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (2046456741/2048000000:ℚ) (9988059235870,9988059235874) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (2032456741/2048000000:ℚ) (9879976856929,9879976856933) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (2030456741/2048000000:ℚ) (9864571967901,9864571967905) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw356,pw400,![pw401,pw402,pw403,pw404]⟩

private def pw405 := cornerPower qLo qHi (2047751179/2048000000:ℚ) (9998074424119,9998074424122) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (2046248821/2048000000:ℚ) (9986450884651,9986450884654) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (2048248821/2048000000:ℚ) (10001925712733,10001925712736) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw400,![pw405,pw406,pw407,pw406]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw374.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw374 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw408 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw399.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw399 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw198,pw170] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw409 := cornerPower qLo qHi (2047647219/2048000000:ℚ) (9997269939038,9997269939042) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (2046352781/2048000000:ℚ) (9987255048312,9987255048315) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (2040352781/2048000000:ℚ) (9940882268730,9940882268733) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (2038352781/2048000000:ℚ) (9925442382078,9925442382081) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw365,pw400,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower qLo qHi (51197401/51200000:ℚ) (9999195457737,9999195457740) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (51202599/51200000:ℚ) (10000804566150,10000804566153) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (51002599/51200000:ℚ) (9938960902303,9938960902306) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw365,pw0,![pw413,pw414,pw415,pw415]⟩

private def pw416 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw416.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw416 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt86 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw170,pw170] (by decide +kernel) (gx:=gap34Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def pw417 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (4095543259/4096000000:ℚ) (9998232681280,9998232681283) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (4094456741/4096000000:ℚ) (9994028959757,9994028959761) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (4080456741/4096000000:ℚ) (9939921568382,9939921568386) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (4078456741/4096000000:ℚ) (9932200793338,9932200793342) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw365,pw417,![pw418,pw419,pw420,pw421]⟩

private def pw422 := cornerPower qLo qHi (4095751179/4096000000:ℚ) (9999037194951,9999037194954) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (4094248821/4096000000:ℚ) (9993224594833,9993224594836) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (4096248821/4096000000:ℚ) (10000962839260,10000962839263) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw417,![pw422,pw423,pw424,pw423]⟩

private def pw425 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw416.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw416 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt91 pt88 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw198,pw170] (by decide +kernel) (gx:=gap35Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw426 := cornerPower qLo qHi (4095647219/4096000000:ℚ) (9998634935129,9998634935132) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (4094352781/4096000000:ℚ) (9993626774309,9993626774312) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (4088352781/4096000000:ℚ) (9970424963207,9970424963210) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (4086352781/4096000000:ℚ) (9962695449970,9962695449974) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw383,pw417,![pw426,pw427,pw428,pw429]⟩

private def pw430 := cornerPower qLo qHi (102397401/102400000:ℚ) (9999597725881,9999597725884) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (102402599/102400000:ℚ) (10000402280088,10000402280091) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (102202599/102400000:ℚ) (9969463210101,9969463210105) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw383,pw0,![pw430,pw431,pw432,pw432]⟩

private def pw433 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw433.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw433 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt90 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw170,pw170] (by decide +kernel) (gx:=gap36Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half true false

private def pw434 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (8191543259/8192000000:ℚ) (9999116326228,9999116326231) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (8190456741/8192000000:ℚ) (9997014315347,9997014315350) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (8176456741/8192000000:ℚ) (9969944082374,9969944082377) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (8174456741/8192000000:ℚ) (9966079118012,9966079118015) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw383,pw434,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower qLo qHi (8191751179/8192000000:ℚ) (9999518593198,9999518593201) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (8190248821/8192000000:ℚ) (9996612085562,9996612085565) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (8192248821/8192000000:ℚ) (10000481415352,10000481415355) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw434,![pw439,pw440,pw441,pw440]⟩

private def pw442 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw433.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw433 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt92 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw198,pw170] (by decide +kernel) (gx:=gap37Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half true true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half false false

private def pw443 := cornerPower qLo qHi (8191647219/8192000000:ℚ) (9999317458967,9999317458970) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (8190352781/8192000000:ℚ) (9996813199708,9996813199711) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (8184352781/8192000000:ℚ) (9985208440382,9985208440385) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (8182352781/8192000000:ℚ) (9981341292869,9981341292872) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw400,pw434,![pw443,pw444,pw445,pw446]⟩

private def pw447 := cornerPower qLo qHi (204797401/204800000:ℚ) (9999798862193,9999798862196) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (204802599/204800000:ℚ) (10000201139297,10000201139300) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (204602599/204800000:ℚ) (9984727296515,9984727296518) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw400,pw0,![pw447,pw448,pw449,pw449]⟩

private def pw450 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (1:ℚ) pw450.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw450 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt94 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw198,pw170,pw170] (by decide +kernel) (gx:=gap39Cap) (gy:=gap44Cap)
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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)], ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)], ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)], ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]]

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

end HlawkaHalfThinBandBox00110Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox11001Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(967199/1000000:ℚ), (258257/1000000:ℚ), (-14091/62500:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)] ![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)] ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)] ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)] ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)] ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)] ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)] ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (258257/1000000:ℚ) (1169835049076,1169835049096) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1741743/1000000:ℚ) (24096319901860,24096319902006) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (354471/1000000:ℚ) (1932423527606,1932423527630) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (645529/1000000:ℚ) (4997164011190,4997164011216) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1354471/1000000:ℚ) (16175214576503,16175214576558) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (14091/62500:ℚ) (943250857847,943250857865) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (139091/62500:ℚ) (35534164320540,35534164320847) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (48409/125000:ℚ) (2223417220684,2223417220710) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (76591/125000:ℚ) (4600736118004,4600736118031) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (201591/125000:ℚ) (21329299946439,21329299946550) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/143:ℚ) (7162871177551,7162871177616) (by decide +kernel)

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_sharp box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (507653/1000000:ℚ) (3414559366524,3414559366552) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (742347/1000000:ℚ) (6236154700848,6236154700871) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1257653/1000000:ℚ) (14381367483956,14381367483994) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (741743/2000000:ℚ) (2076038193938,2076038193963) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1258257/2000000:ℚ) (4797438675242,4797438675269) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (1048107/2000000:ℚ) (3591045354010,3591045354038) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1451893/2000000:ℚ) (6019203576258,6019203576282) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (548107/2000000:ℚ) (1285257406221,1285257406242) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (951893/2000000:ℚ) (3082774367100,3082774367127) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/87:ℚ) (8803577651100,8803577651132) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw32 := cornerPower qLo qHi (132167/200000:ℚ) (5186259094122,5186259094148) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (167833/200000:ℚ) (7573574892562,7573574892579) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (232167/200000:ℚ) (12666563480696,12666563480719) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (2063413/4000000:ℚ) (3502392072094,3502392072122) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2936587/4000000:ℚ) (6127324750562,6127324750585) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (3063413/4000000:ℚ) (6552017618142,6552017618163) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (63413/4000000:ℚ) (14036376632,14036376636) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (2676141/4000000:ℚ) (5288630327978,5288630328004) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (3323859/4000000:ℚ) (7456610162508,7456610162525) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (676141/4000000:ℚ) (597548195870,597548195884) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw39,pw40,pw39,pw41]⟩

private def pw42 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (64/81:ℚ) (9068585876957,9068585876983) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw44] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw47 := cornerPower qLo qHi (1354471/2000000:ℚ) (5391738192182,5391738192208) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1645529/2000000:ℚ) (7340318687333,7340318687351) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (354471/2000000:ℚ) (644141175867,644141175882) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (645529/2000000:ℚ) (1665721337062,1665721337085) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw45,pw52,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw54 := cornerPower qLo qHi (270227/500000:ℚ) (3770792347930,3770792347958) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (354773/500000:ℚ) (5805100857362,5805100857386) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (729773/500000:ℚ) (18208703929823,18208703929899) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw54,pw55,pw55,pw56]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw58,pw59,pw60] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw61 := cornerPower qLo qHi (425803/800000:ℚ) (3680513858218,3680513858246) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (574197/800000:ℚ) (5911794490036,5911794490060) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (174197/800000:ℚ) (892640651640,892640651657) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (774197/800000:ℚ) (9493634483863,9493634483869) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (2741743/4000000:ℚ) (5495578971513,5495578971538) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (3258257/4000000:ℚ) (7224703243982,7224703244001) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1258257/4000000:ℚ) (1599146225079,1599146225102) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw65,pw66,pw67,pw66]⟩

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw68,pw69,pw70] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw71 := cornerPower qLo qHi (173409/250000:ℚ) (5600149013869,5600149013894) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (201591/250000:ℚ) (7109766648846,7109766648865) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (326591/250000:ℚ) (15274162644289,15274162644336) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw71,pw72,pw72,pw73]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw42.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw68,pw75,pw76] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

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

private def pw77 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (814017/1000000:ℚ) (7217011690312,7217011690331) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (935983/1000000:ℚ) (9004524734204,9004524734213) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1064017/1000000:ℚ) (11033478875544,11033478875555) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw77,![pw78,pw79,pw80,pw78]⟩

private def pw81 := cornerPower qLo qHi (3288869/4000000:ℚ) (7332581918352,7332581918370) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (3711131/4000000:ℚ) (8879808418789,8879808418799) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2288869/4000000:ℚ) (4128033285571,4128033285599) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1288869/4000000:ℚ) (1661247235109,1661247235132) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw77,![pw81,pw82,pw83,pw84]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw42.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw85,pw86,pw68] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw87 := cornerPower qLo qHi (967199/1000000:ℚ) (9485126945232,9485126945238) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1032801/1000000:ℚ) (10524848770394,10524848770400) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw87,pw88,pw87,pw87]⟩

private def pw89 := cornerPower qLo qHi (3901597/4000000:ℚ) (9612902492297,9612902492302) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (4098403/4000000:ℚ) (10392708718419,10392708718425) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1901597/4000000:ℚ) (3077158171009,3077158171036) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw89,pw90,pw91,pw91]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw93,pw94,pw70] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw95 := cornerPower qLo qHi (5385083/8000000:ℚ) (5340092414989,5340092415015) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (6614917/8000000:ℚ) (7398380095415,7398380095433) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3385083/8000000:ℚ) (2558490168039,2558490168066) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (614917/8000000:ℚ) (171363493422,171363493430) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (6610539/8000000:ℚ) (7390620788960,7390620788978) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (7389461/8000000:ℚ) (8817691295531,8817691295542) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2610539/8000000:ℚ) (1694876090279,1694876090302) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (610539/8000000:ℚ) (169433790930,169433790937) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw77,![pw99,pw100,pw101,pw102]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw85,pw44,pw69] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw103 := cornerPower qLo qHi (10802967/16000000:ℚ) (5365892371305,5365892371331) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (13197033/16000000:ℚ) (7369328287284,7369328287302) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (4802967/16000000:ℚ) (1484848502494,1484848502517) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3197033/16000000:ℚ) (778969112124,778969112140) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (13253879/16000000:ℚ) (7419703510471,7419703510489) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (14746121/16000000:ℚ) (8786693121641,8786693121651) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3253879/16000000:ℚ) (801035906757,801035906774) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (746121/16000000:ℚ) (77610848862,77610848868) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw27,pw77,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw112.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_sharp box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw85,pw113,pw114] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def box_11010110 : RayRectangle := box_1101011.half true false

private def pw115 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (12028423/16000000:ℚ) (6362169737269,6362169737291) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (13971577/16000000:ℚ) (8066516742250,8066516742265) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (4028423/16000000:ℚ) (1123650812063,1123650812082) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1971577/16000000:ℚ) (362062635745,362062635756) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw27,pw115,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (1507653/2000000:ℚ) (6389689757743,6389689757765) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1742347/2000000:ℚ) (8036521783017,8036521783032) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (257653/2000000:ℚ) (388500541693,388500541704) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (492347/2000000:ℚ) (1084277108710,1084277108730) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw115,![pw120,pw121,pw122,pw123]⟩

private def gap13Cap : ℚ := 4*(pw111.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw42.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw125 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_11010110 : CornerCheck form profiles criticalQ box_11010110 :=
  cornerCheck_sharp box_11010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt10 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw125,pw126,pw69] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11010111 : RayRectangle := box_1101011.half true true

private def box_110101110 : RayRectangle := box_11010111.half false false

private def pw127 := cornerPower qLo qHi (24089647/32000000:ℚ) (6375924267595,6375924267617) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (27910353/32000000:ℚ) (8051514107521,8051514107536) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (6089647/32000000:ℚ) (721012530833,721012530849) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (5910353/32000000:ℚ) (687657307532,687657307547) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw111,pw115,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (26540559/32000000:ℚ) (7434260673786,7434260673804) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (29459441/32000000:ℚ) (8771209147866,8771209147876) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (4540559/32000000:ℚ) (452780132945,452780132958) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (3459441/32000000:ℚ) (294237424365,294237424375) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw111,pw77,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw136 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw136.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw137.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw139 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_110101110 : CornerCheck form profiles criticalQ box_110101110 :=
  cornerCheck_sharp box_110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw138,pw139,pw140] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110101111 : RayRectangle := box_11010111.half false true

private def pw141 := cornerPower qLo qHi (332167/400000:ℚ) (7448828364931,7448828364949) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (367833/400000:ℚ) (8755735255742,8755735255753) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (32167/400000:ℚ) (184086397325,184086397333) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (67833/400000:ℚ) (600617297560,600617297574) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw77,![pw141,pw142,pw143,pw144]⟩

private def gap17Cap : ℚ := 4*(pw135.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw135 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110101111 : CornerCheck form profiles criticalQ box_110101111 :=
  cornerCheck_sharp box_110101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw138,pw114,pw43] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11010111 : CornerCheck form profiles criticalQ box_11010111 :=
  cornerCheck_split box_11010111 false check_110101110 check_110101111

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_split box_1101011 true check_11010110 check_11010111

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw145 := cornerPower qLo qHi (1567199/1600000:ℚ) (9677026626814,9677026626819) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1632801/1600000:ℚ) (10326870012018,10326870012024) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (367199/1600000:ℚ) (970203102491,970203102509) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw145,pw146,pw147,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw148,pw149,pw53] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw150 := cornerPower qLo qHi (15704791/16000000:ℚ) (9709147664205,9709147664210) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16295209/16000000:ℚ) (10294008600911,10294008600916) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1704791/16000000:ℚ) (287544494538,287544494547) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw150,pw151,pw152,pw152]⟩

private def pw153 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt28 pt22 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw148,pw69,pw153] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw154 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2895867/3200000:ℚ) (8536070840827,8536070840839) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3104133/3200000:ℚ) (9529348023380,9529348023386) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (495867/3200000:ℚ) (520620786183,520620786197) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (95867/3200000:ℚ) (38489298520,38489298524) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw27,pw154,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (28991471/32000000:ℚ) (8551400387248,8551400387260) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (31008529/32000000:ℚ) (9513393101612,9513393101618) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2991471/32000000:ℚ) (233697079131,233697079139) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1008529/32000000:ℚ) (41709951747,41709951752) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw111,pw154,![pw159,pw160,pw161,pw162]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw29.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw163 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw165 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_sharp box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt30 pt26 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw92,pw164,pw165] (by decide +kernel) (gx:=gap15Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def box_1101111010 : RayRectangle := box_110111101.half true false

private def box_11011110100 : RayRectangle := box_1101111010.half false false

private def pw166 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (5553203/6400000:ℚ) (7985618868567,7985618868582) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (6046797/6400000:ℚ) (9139520414200,9139520414209) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (753203/6400000:ℚ) (336624075217,336624075228) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (446797/6400000:ℚ) (147120379576,147120379583) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw111,pw166,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (53113919/64000000:ℚ) (7441543203717,7441543203735) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (58886081/64000000:ℚ) (8763470941306,8763470941317) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (7113919/64000000:ℚ) (307491524728,307491524738) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (8886081/64000000:ℚ) (437464352906,437464352918) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw135,pw77,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (55564831/64000000:ℚ) (7993096191209,7993096191224) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (60435169/64000000:ℚ) (9131663804489,9131663804498) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (5564831/64000000:ℚ) (208346354328,208346354336) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (6435169/64000000:ℚ) (262306880620,262306880630) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw135,pw166,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw180 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw180.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw29.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw182 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw183 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_11011110100 : CornerCheck form profiles criticalQ box_11011110100 :=
  cornerCheck_sharp box_11011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw181,pw182,pw183] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11011110101 : RayRectangle := box_1101111010.half false true

private def box_110111101010 : RayRectangle := box_11011110101.half false false

private def pw184 := cornerPower qLo qHi (106260639/128000000:ℚ) (7445185455456,7445185455473) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (117739361/128000000:ℚ) (8759602783363,8759602783374) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (12260639/128000000:ℚ) (242886664271,242886664280) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (19739361/128000000:ℚ) (516660892674,516660892688) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw179,pw77,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (111162463/128000000:ℚ) (7996835820999,7996835821014) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (120837537/128000000:ℚ) (9127736434838,9127736434847) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (9162463/128000000:ℚ) (153075093327,153075093334) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (14837537/128000000:ℚ) (328636478631,328636478641) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw179,pw166,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw193 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw193.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw193 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110111101010 : CornerCheck form profiles criticalQ box_110111101010 :=
  cornerCheck_sharp box_110111101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw181,pw112,pw182] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110111101011 : RayRectangle := box_11011110101.half false true

private def pw194 := cornerPower qLo qHi (868713/1000000:ℚ) (8000576096327,8000576096342) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (943787/1000000:ℚ) (9123809688751,9123809688759) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (56213/1000000:ℚ) (104360980415,104360980421) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (131287/1000000:ℚ) (400326647293,400326647305) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw166,![pw194,pw195,pw196,pw197]⟩

private def gap22Cap : ℚ := 4*(pw192.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw192 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_110111101011 : CornerCheck form profiles criticalQ box_110111101011 :=
  cornerCheck_sharp box_110111101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt27 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw181,pw165,pw198] (by decide +kernel) (gx:=gap22Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11011110101 : CornerCheck form profiles criticalQ box_11011110101 :=
  cornerCheck_split box_11011110101 false check_110111101010 check_110111101011

private theorem check_1101111010 : CornerCheck form profiles criticalQ box_1101111010 :=
  cornerCheck_split box_1101111010 false check_11011110100 check_11011110101

private def box_1101111011 : RayRectangle := box_110111101.half true true

private def box_11011110110 : RayRectangle := box_1101111011.half false false

private def pw199 := cornerPower qLo qHi (58015743/64000000:ℚ) (8559068966585,8559068966597) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (61984257/64000000:ℚ) (9505419341512,9505419341518) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4015743/64000000:ℚ) (124227801609,124227801615) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (3984257/64000000:ℚ) (122687551670,122687551677) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw135,pw154,![pw199,pw200,pw201,pw202]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw75.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011110110 : CornerCheck form profiles criticalQ box_11011110110 :=
  cornerCheck_sharp box_11011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw92,pw112,pw165] (by decide +kernel) (gx:=gap19Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11011110111 : RayRectangle := box_1101111011.half false true

private def box_110111101110 : RayRectangle := box_11011110111.half false false

private def pw203 := cornerPower qLo qHi (116064287/128000000:ℚ) (8562904207525,8562904207537) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (123935713/128000000:ℚ) (9501433386895,9501433386902) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (6064287/128000000:ℚ) (79584366153,79584366159) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (9935713/128000000:ℚ) (174050108409,174050108417) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw179,pw154,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_110111101110 : CornerCheck form profiles criticalQ box_110111101110 :=
  cornerCheck_sharp box_110111101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw70,pw207,pw112] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_110111101111 : RayRectangle := box_11011110111.half false true

private def pw208 := cornerPower qLo qHi (1814017/2000000:ℚ) (8566740082546,8566740082557) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1935983/2000000:ℚ) (9497448049324,9497448049331) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (64017/2000000:ℚ) (42746601010,42746601015) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (185983/2000000:ℚ) (231750798340,231750798349) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw154,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_110111101111 : CornerCheck form profiles criticalQ box_110111101111 :=
  cornerCheck_sharp box_110111101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt37 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw70,pw212,pw183] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11011110111 : CornerCheck form profiles criticalQ box_11011110111 :=
  cornerCheck_split box_11011110111 false check_110111101110 check_110111101111

private theorem check_1101111011 : CornerCheck form profiles criticalQ box_1101111011 :=
  cornerCheck_split box_1101111011 false check_11011110110 check_11011110111

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_split box_110111101 true check_1101111010 check_1101111011

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw213 := cornerPower qLo qHi (31442383/32000000:ℚ) (9725222910502,9725222910507) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (32557617/32000000:ℚ) (10277592394981,10277592394985) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1442383/32000000:ℚ) (73541164799,73541164804) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw111,pw0,![pw213,pw214,pw215,pw215]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw125.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_sharp box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt29 pt31 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw148,pw182,pw165] (by decide +kernel) (gx:=gap15Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def pw216 := cornerPower qLo qHi (1967199/2000000:ℚ) (9741307969530,9741307969535) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (2032801/2000000:ℚ) (10261185860851,10261185860856) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (32801/2000000:ℚ) (14812058781,14812058784) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw216,pw217,pw218,pw218]⟩

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_sharp box_110111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw148,pw207,pw207] (by decide +kernel) (gx:=gap17Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw219 := cornerPower qLo qHi (10868569/16000000:ℚ) (5417629819947,5417629819972) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (13131431/16000000:ℚ) (7311351339178,7311351339196) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (868569/16000000:ℚ) (98746595414,98746595420) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (7131431/16000000:ℚ) (2778228950960,2778228950987) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (13319481/16000000:ℚ) (7477995309140,7477995309157) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (14680519/16000000:ℚ) (8724817735107,8724817735118) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (680519/16000000:ℚ) (67076910917,67076910923) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (4680519/16000000:ℚ) (1425298589873,1425298589895) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw27,pw77,![pw223,pw224,pw225,pw226]⟩

private def gap25Cap : ℚ := 4*(pw111.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt27 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw138,pw140,pw227] (by decide +kernel) (gx:=gap25Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw228 := cornerPower qLo qHi (1090137/1600000:ℚ) (5443567197171,5443567197196) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1309863/1600000:ℚ) (7282426286591,7282426286609) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (109863/1600000:ℚ) (143305547874,143305547881) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (909863/1600000:ℚ) (4087483264322,4087483264349) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (6676141/8000000:ℚ) (7507204300046,7507204300064) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (7323859/8000000:ℚ) (8693940597123,8693940597134) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1323859/8000000:ℚ) (577764445208,577764445222) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3323859/8000000:ℚ) (2485536720834,2485536720860) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw17,pw77,![pw232,pw233,pw234,pw235]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw112.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw138,pw198,pw149] (by decide +kernel) (gx:=gap26Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw236 := cornerPower qLo qHi (3354471/4000000:ℚ) (7565748250501,7565748250519) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (3645529/4000000:ℚ) (8632307619261,8632307619272) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1645529/4000000:ℚ) (2446772895776,2446772895802) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (2645529/4000000:ℚ) (5193067902313,5193067902339) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw12,pw77,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt13 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw138,pw240,pw68] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def box_1110100000 : RayRectangle := box_111010000.half true false

private def pw241 := cornerPower qLo qHi (26606161/32000000:ℚ) (7463406578511,7463406578528) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (29393839/32000000:ℚ) (8740271449932,8740271449943) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (606161/32000000:ℚ) (18612462872,18612462876) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (7393839/32000000:ℚ) (980663650547,980663650565) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw111,pw77,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (27831617/32000000:ℚ) (8015543651461,8015543651476) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (30168383/32000000:ℚ) (9108108941439,9108108941448) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (168383/32000000:ℚ) (2444023933,2444023936) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (6168383/32000000:ℚ) (735843835771,735843835787) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw111,pw166,![pw245,pw246,pw247,pw248]⟩

private def gap27Cap : ℚ := 4*(pw135.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw135 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110100000 : CornerCheck form profiles criticalQ box_1110100000 :=
  cornerCheck_sharp box_1110100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt37 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw181,pw207,pw153] (by decide +kernel) (gx:=gap27Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110100001 : RayRectangle := box_111010000.half true true

private def pw249 := cornerPower qLo qHi (29057073/32000000:ℚ) (8582089921957,8582089921969) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (30942927/32000000:ℚ) (9481512870855,9481512870861) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (942927/32000000:ℚ) (37492329654,37492329658) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4942927/32000000:ℚ) (518003452220,518003452233) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw111,pw154,![pw249,pw250,pw251,pw252]⟩

private theorem check_1110100001 : CornerCheck form profiles criticalQ box_1110100001 :=
  cornerCheck_sharp box_1110100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt40 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw70,pw136,pw114] (by decide +kernel) (gx:=gap27Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111010000 : CornerCheck form profiles criticalQ box_111010000 :=
  cornerCheck_split box_111010000 true check_1110100000 check_1110100001

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw253 := cornerPower qLo qHi (14544937/16000000:ℚ) (8597449900729,8597449900740) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (15455063/16000000:ℚ) (9465587570545,9465587570552) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1455063/16000000:ℚ) (223705428055,223705428064) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (3455063/16000000:ℚ) (880942379423,880942379440) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw27,pw154,![pw253,pw254,pw255,pw256]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw136.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw257 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_111010001 : CornerCheck form profiles criticalQ box_111010001 :=
  cornerCheck_sharp box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt44 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw70,pw207,pw257] (by decide +kernel) (gx:=gap28Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw258 := cornerPower qLo qHi (6301597/6400000:ℚ) (9757402837044,9757402837048) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (6498403/6400000:ℚ) (10244789002571,10244789002575) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (498403/6400000:ℚ) (174949070581,174949070589) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw111,pw0,![pw258,pw259,pw260,pw260]⟩

private def pw261 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_111010010 : CornerCheck form profiles criticalQ box_111010010 :=
  cornerCheck_sharp box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw148,pw212,pw182] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw262 := cornerPower qLo qHi (15770393/16000000:ℚ) (9773507508802,9773507508807) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (16229607/16000000:ℚ) (10228401824191,10228401824196) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (2229607/16000000:ℚ) (439991015853,439991015865) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw262,pw263,pw264,pw264]⟩

private def pw265 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_111010011 : CornerCheck form profiles criticalQ box_111010011 :=
  cornerCheck_sharp box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw183,pw164] (by decide +kernel) (gx:=gap28Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw266 := cornerPower qLo qHi (7901597/8000000:ℚ) (9805746248131,9805746248135) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (8098403/8000000:ℚ) (10195656523378,10195656523382) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (2098403/8000000:ℚ) (1198996925091,1198996925111) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw266,pw267,pw268,pw268]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_sharp box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt53 pt46 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw139,pw240] (by decide +kernel) (gx:=gap26Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw269 := cornerPower qLo qHi (7288869/8000000:ℚ) (8628200257373,8628200257384) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (7711131/8000000:ℚ) (9433766621811,9433766621817) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (1711131/8000000:ℚ) (867723689018,867723689035) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (2711131/8000000:ℚ) (1799548434531,1799548434555) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw17,pw154,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (732167/800000:ℚ) (8689822434635,8689822434647) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (767833/800000:ℚ) (9370243454069,9370243454076) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (367833/800000:ℚ) (2918578418579,2918578418606) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (467833/800000:ℚ) (4272726651434,4272726651461) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw12,pw154,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_sharp box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt55 pt47 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw70,pw277,pw44] (by decide +kernel) (gx:=gap4Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw278 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (14610539/16000000:ℚ) (8658991114596,8658991114607) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (15389461/16000000:ℚ) (9401985237993,9401985237999) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (5389461/16000000:ℚ) (1782325014684,1782325014708) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (7389461/16000000:ℚ) (2939230431842,2939230431869) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw278,pw154,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (3167199/3200000:ℚ) (9838024153727,9838024153731) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (3232801/3200000:ℚ) (10162949990949,10162949990953) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1232801/3200000:ℚ) (2205048716358,2205048716383) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw278,pw0,![pw283,pw284,pw285,pw285]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_sharp box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt54 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw13,pw277] (by decide +kernel) (gx:=gap29Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw286 := cornerPower qLo qHi (3967199/4000000:ℚ) (9870341191900,9870341191904) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (4032801/4000000:ℚ) (10130282259537,10130282259541) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (2032801/4000000:ℚ) (3420395286949,3420395286977) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw286,pw287,pw288,pw288]⟩

private def pw289 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw289.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw290 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private def pw291 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_sharp box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw290,pw291] (by decide +kernel) (gx:=gap30Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw292 := cornerPower qLo qHi (423409/500000:ℚ) (7683338834088,7683338834104) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (451591/500000:ℚ) (8509527913692,8509527913704) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (576591/500000:ℚ) (12534464331942,12534464331964) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw77,![pw292,pw293,pw293,pw294]⟩

private def pw295 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw296 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt47 pt14 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw295,pw138,pw163,pw296] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw297 := cornerPower qLo qHi (923409/1000000:ℚ) (8813551591899,8813551591909) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (951591/1000000:ℚ) (9243673020583,9243673020591) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (1076591/1000000:ℚ) (11240851973928,11240851973940) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw154,![pw297,pw298,pw298,pw299]⟩

private def pw300 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_sharp box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt56 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw70,pw181,pw300] (by decide +kernel) (gx:=gap8Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw301 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (3814017/4000000:ℚ) (9273147097068,9273147097076) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (3935983/4000000:ℚ) (9747528657353,9747528657358) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (1935983/4000000:ℚ) (3165816016439,3165816016467) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (2185983/4000000:ℚ) (3837822641373,3837822641400) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw12,pw301,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (7354471/8000000:ℚ) (8751606312715,8751606312726) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (7645529/8000000:ℚ) (9306878826345,9306878826353) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (5645529/8000000:ℚ) (5755193182686,5755193182711) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (6645529/8000000:ℚ) (7452718888864,7452718888881) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw77,pw154,![pw306,pw307,pw308,pw309]⟩

private def pw310 := cornerPower qLo qHi (1532167/1600000:ℚ) (9336427049453,9336427049460) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (1567833/1600000:ℚ) (9683232135959,9683232135964) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (1167833/1600000:ℚ) (6071184527378,6071184527401) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1267833/1600000:ℚ) (6915553875192,6915553875212) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw77,pw301,![pw310,pw311,pw312,pw313]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw125.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_sharp box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw92,pw58,pw45] (by decide +kernel) (gx:=gap9Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw314 := cornerPower qLo qHi (15288869/16000000:ℚ) (9304767219349,9304767219357) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (15711131/16000000:ℚ) (9715360765977,9715360765982) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (9711131/16000000:ℚ) (4532111774868,4532111774895) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (10711131/16000000:ℚ) (5293773584056,5293773584082) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw115,pw301,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (15901597/16000000:ℚ) (9902697329059,9902697329062) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (16098403/16000000:ℚ) (10097653361868,10097653361872) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (10098403/16000000:ℚ) (4821896109906,4821896109933) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw115,pw0,![pw318,pw319,pw320,pw320]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw85.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt59 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw31,pw44] (by decide +kernel) (gx:=gap14Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw321 := cornerPower qLo qHi (7967199/8000000:ℚ) (9935092531709,9935092531712) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8032801/8000000:ℚ) (10065063330763,10065063330767) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (6032801/8000000:ℚ) (6393366212618,6393366212641) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw77,pw0,![pw321,pw322,pw323,pw323]⟩

private def pw324 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_sharp box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt64 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw124,pw324] (by decide +kernel) (gx:=gap16Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw325 := cornerPower qLo qHi (1923409/2000000:ℚ) (9399865692023,9399865692030) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (1951591/2000000:ℚ) (9619092796376,9619092796381) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (2076591/2000000:ℚ) (10613732265767,10613732265774) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw301,![pw325,pw326,pw326,pw327]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt61 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw92,pw92,pw94] (by decide +kernel) (gx:=gap10Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw328 := cornerPower qLo qHi (15354471/16000000:ℚ) (9368126552076,9368126552084) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (15645529/16000000:ℚ) (9651142801368,9651142801373) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (13645529/16000000:ℚ) (7770199454950,7770199454966) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (14645529/16000000:ℚ) (8691881425865,8691881425876) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw154,pw301,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (15967199/16000000:ℚ) (9967526766455,9967526766458) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (16032801/16000000:ℚ) (10032512199136,10032512199140) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (14032801/16000000:ℚ) (8122613431387,8122613431401) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw154,pw0,![pw332,pw333,pw334,pw334]⟩

private def pw335 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt67 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw335,pw138] (by decide +kernel) (gx:=gap18Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw336 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (3132167/3200000:ℚ) (9666111823209,9666111823215) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (3167833/3200000:ℚ) (9841145674345,9841145674349) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (2767833/3200000:ℚ) (7945685327427,7945685327442) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (2867833/3200000:ℚ) (8405468672545,8405468672558) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw154,pw336,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (3923409/4000000:ℚ) (9698219498555,9698219498560) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (3951591/4000000:ℚ) (9808863985375,9808863985379) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (4076591/4000000:ℚ) (10305179807813,10305179807818) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw336,![pw341,pw342,pw342,pw343]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw85.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt68 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw261,pw261,pw93] (by decide +kernel) (gx:=gap24Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def pw344 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (15814017/16000000:ℚ) (9816392320280,9816392320284) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (15935983/16000000:ℚ) (9936658911778,9936658911782) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (13935983/16000000:ℚ) (8033969622647,8033969622662) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (14185983/16000000:ℚ) (8263594383706,8263594383719) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw154,pw344,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (7923409/8000000:ℚ) (9848683141759,9848683141763) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (7951591/8000000:ℚ) (9904261822264,9904261822267) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (8076591/8000000:ℚ) (10152166673392,10152166673396) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw344,![pw349,pw350,pw350,pw351]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw70.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt73 pt72 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw261,pw261,pw148] (by decide +kernel) (gx:=gap24Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw352 := cornerPower qLo qHi (6332167/6400000:ℚ) (9832532838733,9832532838737) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (6367833/6400000:ℚ) (9920455486126,9920455486129) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (5967833/6400000:ℚ) (8951076905560,8951076905570) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (6067833/6400000:ℚ) (9189965821294,9189965821303) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw301,pw344,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower qLo qHi (31967199/32000000:ℚ) (9983758510455,9983758510458) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (32032801/32000000:ℚ) (10016251230939,10016251230943) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (30032801/32000000:ℚ) (9043316310360,9043316310369) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw301,pw0,![pw356,pw357,pw358,pw358]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw92.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt70 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw181,pw181] (by decide +kernel) (gx:=gap31Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw359 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (31814017/32000000:ℚ) (9908039190759,9908039190762) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (31935983/32000000:ℚ) (9968310887734,9968310887737) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (29935983/32000000:ℚ) (8997152981747,8997152981756) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (30185983/32000000:ℚ) (9116532234966,9116532234974) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw301,pw359,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (15923409/16000000:ℚ) (9924235132577,9924235132580) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (15951591/16000000:ℚ) (9952088422215,9952088422218) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (16076591/16000000:ℚ) (10075977320494,10075977320497) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw359,![pw364,pw365,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw92.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw261,pw261,pw265] (by decide +kernel) (gx:=gap32Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw368 := cornerPower qLo qHi (12732167/12800000:ℚ) (9916135941305,9916135941308) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (12767833/12800000:ℚ) (9960198436027,9960198436031) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (12367833/12800000:ℚ) (9470177807216,9470177807223) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (12467833/12800000:ℚ) (9591826711117,9591826711123) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw336,pw359,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (63967199/64000000:ℚ) (9991878037293,9991878037296) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (64032801/64000000:ℚ) (10008124398053,10008124398056) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (62032801/64000000:ℚ) (9517221023013,9517221023019) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw336,pw0,![pw372,pw373,pw374,pw374]⟩

private def pw375 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw375.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw375 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt76 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw92,pw92] (by decide +kernel) (gx:=gap33Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw376 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (63814017/64000000:ℚ) (9953980400591,9953980400594) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (63935983/64000000:ℚ) (9984150803758,9984150803761) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (61935983/64000000:ℚ) (9493688660912,9493688660918) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (62185983/64000000:ℚ) (9554496991634,9554496991640) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw336,pw376,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (31923409/32000000:ℚ) (9962090983250,9962090983253) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (31951591/32000000:ℚ) (9976033595563,9976033595567) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (32076591/32000000:ℚ) (10037962129971,10037962129974) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw376,![pw381,pw382,pw382,pw383]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw70.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw384 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw375.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw375 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw261,pw261,pw265] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw385 := cornerPower qLo qHi (25532167/25600000:ℚ) (9958035387166,9958035387170) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (25567833/25600000:ℚ) (9980091895083,9980091895086) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (25167833/25600000:ℚ) (9733758401986,9733758401991) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (25267833/25600000:ℚ) (9795128648042,9795128648046) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw344,pw376,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (127967199/128000000:ℚ) (9995938714195,9995938714198) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (128032801/128000000:ℚ) (10004061894640,10004061894643) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (126032801/128000000:ℚ) (9757508488776,9757508488781) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw344,pw0,![pw389,pw390,pw391,pw391]⟩

private def pw392 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw392.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw392 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt80 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw261,pw261] (by decide +kernel) (gx:=gap34Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw393 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (127814017/128000000:ℚ) (9976980407521,9976980407524) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (127935983/128000000:ℚ) (9992074242092,9992074242095) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (125935983/128000000:ℚ) (9745630775208,9745630775212) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (126185983/128000000:ℚ) (9776311889811,9776311889815) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw344,pw393,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (63923409/64000000:ℚ) (9981038849172,9981038849175) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (63951591/64000000:ℚ) (9988014144729,9988014144732) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (64076591/64000000:ℚ) (10018974429128,10018974429131) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw393,![pw398,pw399,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw392.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw392 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt82 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw261,pw261,pw265] (by decide +kernel) (gx:=gap35Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw402 := cornerPower qLo qHi (51132167/51200000:ℚ) (9979009552200,9979009552203) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (51167833/51200000:ℚ) (9990044117286,9990044117289) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (50767833/51200000:ℚ) (9866547757318,9866547757322) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (50867833/51200000:ℚ) (9897368681084,9897368681088) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw359,pw393,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (255967199/256000000:ℚ) (9997969280988,9997969280991) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (256032801/256000000:ℚ) (10002030871218,10002030871221) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (254032801/256000000:ℚ) (9878479628663,9878479628667) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw359,pw0,![pw406,pw407,pw408,pw408]⟩

private def pw409 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw409.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt84 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw261,pw261] (by decide +kernel) (gx:=gap36Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def pw410 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (255814017/256000000:ℚ) (9988487756305,9988487756309) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (255935983/256000000:ℚ) (9996036831129,9996036831132) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (253935983/256000000:ℚ) (9872513027704,9872513027708) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (254185983/256000000:ℚ) (9887922490180,9887922490183) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw359,pw410,![pw411,pw412,pw413,pw414]⟩

private def pw415 := cornerPower qLo qHi (127923409/128000000:ℚ) (9990517764385,9990517764388) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (127951591/128000000:ℚ) (9994006409205,9994006409208) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (128076591/128000000:ℚ) (10009485555187,10009485555190) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw410,![pw415,pw416,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw409.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt86 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw261,pw261,pw265] (by decide +kernel) (gx:=gap37Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw419 := cornerPower qLo qHi (102332167/102400000:ℚ) (9989502741314,9989502741317) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (102367833/102400000:ℚ) (9995021601138,9995021601141) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (101967833/102400000:ℚ) (9933191163897,9933191163900) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (102067833/102400000:ℚ) (9948635496010,9948635496013) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw376,pw410,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (511967199/512000000:ℚ) (9998984621467,9998984621470) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (512032801/512000000:ℚ) (10001015416583,10001015416586) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (510032801/512000000:ℚ) (9939171270576,9939171270580) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw376,pw0,![pw423,pw424,pw425,pw425]⟩

private def pw426 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw426.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt88 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw261,pw261] (by decide +kernel) (gx:=gap39Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def pw427 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (511814017/512000000:ℚ) (9994243266381,9994243266384) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (511935983/512000000:ℚ) (9998018343088,9998018343091) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (509935983/512000000:ℚ) (9936181051195,9936181051198) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (510185983/512000000:ℚ) (9943902967735,9943902967738) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw376,pw427,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (255923409/256000000:ℚ) (9995258467193,9995258467196) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (255951591/256000000:ℚ) (9997003038825,9997003038828) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (256076591/256000000:ℚ) (10004742362697,10004742362701) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw427,![pw432,pw433,pw433,pw434]⟩

private def pw435 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw426.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt93 pt90 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw261,pw261,pw265] (by decide +kernel) (gx:=gap40Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw436 := cornerPower qLo qHi (204732167/204800000:ℚ) (9994750862030,9994750862033) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (204767833/204800000:ℚ) (9997510686200,9997510686203) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (204367833/204800000:ℚ) (9966574921431,9966574921434) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (204467833/204800000:ℚ) (9974305545113,9974305545117) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw393,pw427,![pw436,pw437,pw438,pw439]⟩

private def pw440 := cornerPower qLo qHi (1023967199/1024000000:ℚ) (9999492305976,9999492305979) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (1024032801/1024000000:ℚ) (10000507703534,10000507703537) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (1022032801/1024000000:ℚ) (9969568513055,9969568513058) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw393,pw0,![pw440,pw441,pw442,pw442]⟩

private def pw443 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw443.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw443 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw261,pw261] (by decide +kernel) (gx:=gap41Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half true false

private def pw444 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (1023814017/1024000000:ℚ) (9997121480258,9997121480261) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (1023935983/1024000000:ℚ) (9999009153425,9999009153428) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (1021935983/1024000000:ℚ) (9968071675767,9968071675771) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (1022185983/1024000000:ℚ) (9971936925271,9971936925274) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw393,pw444,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (511923409/512000000:ℚ) (9997629129853,9997629129856) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (511951591/512000000:ℚ) (9998501477969,9998501477972) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (512076591/512000000:ℚ) (10002371077618,10002371077621) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw0,pw444,![pw449,pw450,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw443.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw443 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt97 pt94 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw261,pw261,pw265] (by decide +kernel) (gx:=gap42Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half true true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half false false

private def pw453 := cornerPower qLo qHi (409532167/409600000:ℚ) (9997375303866,9997375303869) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (409567833/409600000:ℚ) (9998755314508,9998755314511) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (409167833/409600000:ℚ) (9983282297851,9983282297855) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (409267833/409600000:ℚ) (9987149722861,9987149722865) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw410,pw444,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (2047967199/2048000000:ℚ) (9999746151798,9999746151801) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (2048032801/2048000000:ℚ) (10000253850577,10000253850580) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (2046032801/2048000000:ℚ) (9984779977678,9984779977681) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw410,pw0,![pw457,pw458,pw459,pw459]⟩

private def pw460 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (1:ℚ) pw460.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((1:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw460 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt96 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw265,pw261,pw261] (by decide +kernel) (gx:=gap43Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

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
  cornerCheck_split box_11111111111 false check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 true check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 true check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 false check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 true check_111110 check_111111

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

def weights : Fin 9 → Fin 4 → ℚ := ![![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)]]

def coeffs : Fin 9 → Fin 3 → ℚ := ![![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)], ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)], ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)], ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)], ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 9) :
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

end HlawkaHalfThinBandBox11001Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)], ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)], ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)], ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 9 → Fin 4 → ℚ := ![![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)]]
      let A : Fin 9 → Fin 3 → ℚ := ![![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)], ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)], ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)], ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)], ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 9,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox00110Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox00110Chart2.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 1 HlawkaHalfThinBandBox11001Chart1.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox11001Chart1.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

