-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r111111
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:15:38.270853+00:00
-- url     : https://prove2.me/submissions/3ffe3cb3-2a39-4714-8511-1cf047be96d4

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

namespace HlawkaHalfThinBandBox0010010Chart0R111111

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(2439/2500:ℚ), (626417/1000000:ℚ), (-602017/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)] ![(38003/500000:ℚ), (45001417/100000000:ℚ), (47397983/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)] ![(17439/250000:ℚ), (45626417/100000000:ℚ), (47397983/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)] ![(17439/250000:ℚ), (45001417/100000000:ℚ), (48022983/100000000:ℚ)],
  cornerProfileOf 0 ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)] ![(26439/400000:ℚ), (71626417/160000000:ℚ), (77797983/160000000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)] ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)] ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)] ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (11/25:ℚ), (1/20:ℚ), (1/100:ℚ)] ![(3/50:ℚ), (9/20:ℚ), (49/100:ℚ)]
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

private def box_111111 : RayRectangle := ⟨⟨(3/4:ℚ),(1:ℚ)⟩,⟨(3/4:ℚ),(1:ℚ)⟩⟩

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def box_1111110000 : RayRectangle := box_111111000.half false false

private def box_11111100000 : RayRectangle := box_1111110000.half true false

private def pw0 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (15061/20000:ℚ) (6379260871237,6379260871259) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (14939/20000:ℚ) (6297552969091,6297552969114) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (19939/20000:ℚ) (9951701785710,9951701785714) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw3,pw3]⟩

private def pw4 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (49797217/64000000:ℚ) (6718601260756,6718601260777) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (48202783/64000000:ℚ) (6380851784886,6380851784908) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (64202783/64000000:ℚ) (10050265808139,10050265808143) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (62202783/64000000:ℚ) (9558588447878,9558588447884) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw4,![pw5,pw6,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (24471183/32000000:ℚ) (6536718338630,6536718338652) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (25528817/32000000:ℚ) (6990119618239,6990119618259) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (31528817/32000000:ℚ) (9767629819976,9767629819980) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33528817/32000000:ℚ) (10767736507518,10767736507526) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw0,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (50544383/64000000:ℚ) (6879076367935,6879076367956) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (51455617/64000000:ℚ) (7076675256200,7076675256220) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (63455617/64000000:ℚ) (9865519135634,9865519135638) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (65455617/64000000:ℚ) (10362874645203,10362874645208) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw4,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw19.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_11111100000 : CornerCheck form profiles criticalQ box_11111100000 :=
  cornerCheck_sharp box_11111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw22,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_11111100001 : RayRectangle := box_1111110000.half true true

private def box_111111000010 : RayRectangle := box_11111100001.half false false

private def pw25 := cornerPower qLo qHi (25699617/32000000:ℚ) (7064388862779,7064388862798) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (24300383/32000000:ℚ) (6464553885561,6464553885583) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (32300383/32000000:ℚ) (10149187883074,10149187883078) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (30300383/32000000:ℚ) (9171353650226,9171353650234) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw9,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower qLo qHi (125427/160000:ℚ) (6798664065651,6798664065671) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (124573/160000:ℚ) (6725441850612,6725441850633) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (159573/160000:ℚ) (9957734342097,9957734342100) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw4,pw4,![pw29,pw30,pw31,pw31]⟩

private def pw32 := cornerPower qLo qHi (51772817/64000000:ℚ) (7145942883924,7145942883943) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (50227183/64000000:ℚ) (6810777922386,6810777922407) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (64227183/64000000:ℚ) (10056320342963,10056320342966) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (62227183/64000000:ℚ) (9564531952248,9564531952254) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw4,pw9,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) pw36.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_111111000010 : CornerCheck form profiles criticalQ box_111111000010 :=
  cornerCheck_sharp box_111111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw21,pw23,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_111111000011 : RayRectangle := box_11111100001.half false true

private def pw38 := cornerPower qLo qHi (65183/80000:ℚ) (7227841872651,7227841872670) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (64817/80000:ℚ) (7163623395388,7163623395408) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (79817/80000:ℚ) (9963768247597,9963768247600) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw9,pw9,![pw38,pw39,pw40,pw40]⟩

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_111111000011 : CornerCheck form profiles criticalQ box_111111000011 :=
  cornerCheck_sharp box_111111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw22,pw23,pw42] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_11111100001 : CornerCheck form profiles criticalQ box_11111100001 :=
  cornerCheck_split box_11111100001 false check_111111000010 check_111111000011

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_split box_1111110000 true check_11111100000 check_11111100001

private def box_1111110001 : RayRectangle := box_111111000.half false true

private def pw43 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (12422383/16000000:ℚ) (6695588265592,6695588265613) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (13577617/16000000:ℚ) (7708996241055,7708996241071) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (15577617/16000000:ℚ) (9584829300631,9584829300637) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (17577617/16000000:ℚ) (11607264789256,11607264789271) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (26446783/32000000:ℚ) (7392670651662,7392670651680) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (27553217/32000000:ℚ) (7888834342606,7888834342621) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31553217/32000000:ℚ) (9779613456142,9779613456146) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (33553217/32000000:ℚ) (10780158962357,10780158962366) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw9,![pw48,pw49,pw50,pw51]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw22.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_sharp box_1111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw52,pw37,pw53] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 false check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half true true

private def box_1111110010 : RayRectangle := box_111111001.half false false

private def pw54 := cornerPower qLo qHi (13650817/16000000:ℚ) (7774972564998,7774972565014) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (12349183/16000000:ℚ) (6633162461583,6633162461604) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (16349183/16000000:ℚ) (10348102529748,10348102529753) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (14349183/16000000:ℚ) (8414778182422,8414778182435) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw43,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (27675217/32000000:ℚ) (7944268962043,7944268962058) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (26324783/32000000:ℚ) (7338692178442,7338692178460) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (32324783/32000000:ℚ) (10161342138861,10161342138865) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (30324783/32000000:ℚ) (9183062019316,9183062019324) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw9,pw43,![pw58,pw59,pw60,pw61]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_sharp box_1111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw41,pw42,pw37] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half false true

private def box_11111100110 : RayRectangle := box_1111110011.half true false

private def box_111111001100 : RayRectangle := box_11111100110.half false false

private def box_1111110011000 : RayRectangle := box_111111001100.half true false

private def pw62 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (105894817/128000000:ℚ) (7404601518094,7404601518112) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (104105183/128000000:ℚ) (7207244260806,7207244260825) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (128105183/128000000:ℚ) (10013027435483,10013027435486) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (126105183/128000000:ℚ) (9766391860976,9766391860981) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw9,pw62,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (52519983/64000000:ℚ) (7310084801071,7310084801089) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (53480017/64000000:ℚ) (7523003282644,7523003282662) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (63480017/64000000:ℚ) (9871532361647,9871532361651) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (65480017/64000000:ℚ) (10368998000892,10368998000898) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw67,pw9,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (106641983/128000000:ℚ) (7487578479406,7487578479423) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (107358017/128000000:ℚ) (7567417842910,7567417842927) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (127358017/128000000:ℚ) (9920623022898,9920623022902) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (129358017/128000000:ℚ) (10168677761413,10168677761417) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw67,pw62,![pw72,pw73,pw74,pw75]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw22.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) pw22.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private theorem check_1111110011000 : CornerCheck form profiles criticalQ box_1111110011000 :=
  cornerCheck_sharp box_1111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw77,pw23,pw42] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1111110011001 : RayRectangle := box_111111001100.half true true

private def pw78 := cornerPower qLo qHi (53748417/64000000:ℚ) (7582932388631,7582932388648) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (52251583/64000000:ℚ) (7250962782668,7250962782687) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (64251583/64000000:ℚ) (10062376223423,10062376223426) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (62251583/64000000:ℚ) (9570476820040,9570476820046) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw9,pw67,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (27061/32000:ℚ) (7666638804261,7666638804278) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (26939/32000:ℚ) (7611928820506,7611928820523) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (31939/32000:ℚ) (9969803501996,9969803501999) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw82,pw83,pw84,pw84]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (53/64:ℚ) (27/32:ℚ) pw41.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((53/64:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private theorem check_1111110011001 : CornerCheck form profiles criticalQ box_1111110011001 :=
  cornerCheck_sharp box_1111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw77,pw23,pw23] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_111111001100 : CornerCheck form profiles criticalQ box_111111001100 :=
  cornerCheck_split box_111111001100 true check_1111110011000 check_1111110011001

private def box_111111001101 : RayRectangle := box_11111100110.half false true

private def pw86 := cornerPower qLo qHi (54495583/64000000:ℚ) (7750683892108,7750683892124) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (55504417/64000000:ℚ) (7979326206015,7979326206030) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (63504417/64000000:ℚ) (9877546939848,9877546939852) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (65504417/64000000:ℚ) (10375122691473,10375122691478) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw43,pw67,![pw86,pw87,pw88,pw89]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw77.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001101 : CornerCheck form profiles criticalQ box_111111001101 :=
  cornerCheck_sharp box_111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt9 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw52,pw37,pw24] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_11111100110 : CornerCheck form profiles criticalQ box_11111100110 :=
  cornerCheck_split box_11111100110 false check_111111001100 check_111111001101

private def box_11111100111 : RayRectangle := box_1111110011.half true true

private def box_111111001110 : RayRectangle := box_11111100111.half false false

private def pw90 := cornerPower qLo qHi (55724017/64000000:ℚ) (8029420930933,8029420930948) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (54275983/64000000:ℚ) (7701239436632,7701239436649) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (64275983/64000000:ℚ) (10068433449309,10068433449312) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (62275983/64000000:ℚ) (9576423051031,9576423051037) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw90,pw91,pw92,pw93]⟩

private theorem check_111111001110 : CornerCheck form profiles criticalQ box_111111001110 :=
  cornerCheck_sharp box_111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt11 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw85,pw23,pw37] (by decide +kernel) (gx:=gap4Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_111111001111 : RayRectangle := box_11111100111.half false true

private def box_1111110011110 : RayRectangle := box_111111001111.half true false

private def pw94 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (109846017/128000000:ℚ) (7847256109899,7847256109915) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (108153983/128000000:ℚ) (7656536067475,7656536067492) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (128153983/128000000:ℚ) (10019073682707,10019073682710) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (126153983/128000000:ℚ) (9772382720998,9772382721002) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw67,pw94,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (110593183/128000000:ℚ) (7932024110606,7932024110621) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (111406817/128000000:ℚ) (8024714841222,8024714841237) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (127406817/128000000:ℚ) (9926648620681,9926648620684) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (129406817/128000000:ℚ) (10174758521419,10174758521423) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw43,pw94,![pw99,pw100,pw101,pw102]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw77.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110011110 : CornerCheck form profiles criticalQ box_1111110011110 :=
  cornerCheck_sharp box_1111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw52,pw23,pw42] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1111110011111 : RayRectangle := box_111111001111.half true true

private def pw103 := cornerPower qLo qHi (35061/40000:ℚ) (8114907496465,8114907496479) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (34939/40000:ℚ) (8070198423682,8070198423697) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (39939/40000:ℚ) (9975840105080,9975840105083) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw103,pw104,pw105,pw105]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (55/64:ℚ) (7/8:ℚ) pw85.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((55/64:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private theorem check_1111110011111 : CornerCheck form profiles criticalQ box_1111110011111 :=
  cornerCheck_sharp box_1111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw52,pw23,pw23] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_111111001111 : CornerCheck form profiles criticalQ box_111111001111 :=
  cornerCheck_split box_111111001111 true check_1111110011110 check_1111110011111

private theorem check_11111100111 : CornerCheck form profiles criticalQ box_11111100111 :=
  cornerCheck_split box_11111100111 false check_111111001110 check_111111001111

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_split box_1111110011 true check_11111100110 check_11111100111

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 false check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw107 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (6397983/8000000:ℚ) (7017530266981,7017530267000) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (7602017/8000000:ℚ) (9223067932213,9223067932221) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (9602017/8000000:ℚ) (13355000657986,13355000658015) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw107,pw0,![pw108,pw109,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (27193949/32000000:ℚ) (7726423278395,7726423278412) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (30806051/32000000:ℚ) (9415123286738,9415123286745) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (36806051/32000000:ℚ) (12482942640029,12482942640051) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw107,pw9,![pw111,pw112,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw115,pw37,pw116] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def box_1111110110 : RayRectangle := box_111111011.half false false

private def pw117 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (13410183/16000000:ℚ) (7558867100056,7558867100074) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (14589817/16000000:ℚ) (8639534311284,8639534311295) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (15589817/16000000:ℚ) (9596729702904,9596729702910) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (17589817/16000000:ℚ) (11620036140858,11620036140873) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw117,pw9,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (28422383/32000000:ℚ) (8286880719641,8286880719655) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (29577617/32000000:ℚ) (8827042308353,8827042308364) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31577617/32000000:ℚ) (9791602514327,9791602514332) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (33577617/32000000:ℚ) (10792586702665,10792586702674) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw117,pw43,![pw122,pw123,pw124,pw125]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw52.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private theorem check_1111110110 : CornerCheck form profiles criticalQ box_1111110110 :=
  cornerCheck_sharp box_1111110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt21 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw126,pw37,pw53] (by decide +kernel) (gx:=gap11Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_1111110111 : RayRectangle := box_111111011.half false true

private def pw127 := cornerPower qLo qHi (14397983/16000000:ℚ) (8460181322035,8460181322047) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15602017/16000000:ℚ) (9608635554065,9608635554071) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (17602017/16000000:ℚ) (11632812675106,11632812675121) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw107,pw43,![pw127,pw128,pw128,pw129]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw126.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw131 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_1111110111 : CornerCheck form profiles criticalQ box_1111110111 :=
  cornerCheck_sharp box_1111110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw131,pw37,pw132] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_split box_111111011 false check_1111110110 check_1111110111

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half false false

private def pw133 := cornerPower qLo qHi (7626417/8000000:ℚ) (9270031677007,9270031677015) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (6373583/8000000:ℚ) (6975159621897,6975159621917) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (8373583/8000000:ℚ) (10750188624633,10750188624641) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw107,![pw133,pw134,pw135,pw134]⟩

private def pw136 := cornerPower qLo qHi (30879251/32000000:ℚ) (9450606396643,9450606396649) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (27120749/32000000:ℚ) (7693485514600,7693485514616) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (33120749/32000000:ℚ) (10560766991510,10560766991517) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw9,pw107,![pw136,pw137,pw138,pw137]⟩

private def pw139 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw140 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_sharp box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt27 pt11 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw85,pw139,pw140] (by decide +kernel) (gx:=gap0Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half false true

private def box_1111111010 : RayRectangle := box_111111101.half true false

private def pw141 := cornerPower qLo qHi (14638617/16000000:ℚ) (8685380555676,8685380555687) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (13361383/16000000:ℚ) (7515316103281,7515316103299) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16361383/16000000:ℚ) (10360344131776,10360344131781) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (14361383/16000000:ℚ) (8426120512764,8426120512776) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw9,pw117,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (29650817/32000000:ℚ) (8861691750010,8861691750020) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (28349183/32000000:ℚ) (8253079428217,8253079428231) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (32349183/32000000:ℚ) (10173501762574,10173501762578) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (30349183/32000000:ℚ) (9194775900528,9194775900536) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw43,pw117,![pw145,pw146,pw147,pw148]⟩

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_sharp box_1111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt29 pt21 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw106,pw42,pw37] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1111111011 : RayRectangle := box_111111101.half true true

private def pw149 := cornerPower qLo qHi (15626417/16000000:ℚ) (9632463595980,9632463595986) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (14373583/16000000:ℚ) (8437468480804,8437468480816) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16373583/16000000:ℚ) (10372591074537,10372591074542) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw43,pw107,![pw149,pw150,pw151,pw150]⟩

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_sharp box_1111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw130,pw139,pw140] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 true check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 false check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def box_111111110000 : RayRectangle := box_11111111000.half false false

private def box_1111111100000 : RayRectangle := box_111111110000.half true false

private def pw152 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (113797217/128000000:ℚ) (8299324865553,8299324865567) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (112202783/128000000:ℚ) (8115776812977,8115776812992) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (128202783/128000000:ℚ) (10025121276876,10025121276879) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (126202783/128000000:ℚ) (9778374936786,9778374936791) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw43,pw152,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (56471183/64000000:ℚ) (8200727732012,8200727732026) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (57528817/64000000:ℚ) (8445491032568,8445491032581) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (63528817/64000000:ℚ) (9883562870022,9883562870026) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (65528817/64000000:ℚ) (10381248716738,10381248716744) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw157,pw43,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (114544383/128000000:ℚ) (8385857448099,8385857448112) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (115455617/128000000:ℚ) (8491839130729,8491839130741) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (127455617/128000000:ℚ) (9932675568682,9932675568686) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (129455617/128000000:ℚ) (10180840622943,10180840622948) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw157,pw152,![pw162,pw163,pw164,pw165]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw52.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw52.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100000 : CornerCheck form profiles criticalQ box_1111111100000 :=
  cornerCheck_sharp box_1111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw130,pw23,pw42] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1111111100001 : RayRectangle := box_111111110000.half true true

private def pw166 := cornerPower qLo qHi (57699617/64000000:ℚ) (8485267217470,8485267217483) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (56300383/64000000:ℚ) (8161449869392,8161449869406) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (64300383/64000000:ℚ) (10074492020408,10074492020411) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (62300383/64000000:ℚ) (9582370645000,9582370645006) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw43,pw157,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (145183/160000:ℚ) (8572508010387,8572508010399) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (144817/160000:ℚ) (8538280779783,8538280779795) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (159817/160000:ℚ) (9981878056636,9981878056639) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw170,pw171,pw172,pw172]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (57/64:ℚ) (29/32:ℚ) pw106.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw173 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private theorem check_1111111100001 : CornerCheck form profiles criticalQ box_1111111100001 :=
  cornerCheck_sharp box_1111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw130,pw23,pw23] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_split box_111111110000 true check_1111111100000 check_1111111100001

private def box_111111110001 : RayRectangle := box_11111111000.half false true

private def pw174 := cornerPower qLo qHi (58446783/64000000:ℚ) (8660077714375,8660077714386) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (59553217/64000000:ℚ) (8921352471190,8921352471200) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (63553217/64000000:ℚ) (9889580151953,9889580151957) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (65553217/64000000:ℚ) (10387376076482,10387376076488) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw117,pw157,![pw174,pw175,pw176,pw177]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw130.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_sharp box_111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt36 pt25 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw126,pw37,pw24] (by decide +kernel) (gx:=gap16Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 false check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def box_111111110010 : RayRectangle := box_11111111001.half false false

private def pw178 := cornerPower qLo qHi (59675217/64000000:ℚ) (8950336874219,8950336874229) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (58324783/64000000:ℚ) (8631444197160,8631444197171) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (64324783/64000000:ℚ) (10080551936508,10080551936511) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (62324783/64000000:ℚ) (9588319601726,9588319601731) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw157,pw117,![pw178,pw179,pw180,pw181]⟩

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_sharp box_111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt30 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw173,pw23,pw37] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half false true

private def box_1111111100110 : RayRectangle := box_111111110011.half true false

private def box_11111111001100 : RayRectangle := box_1111111100110.half false false

private def box_111111110011000 : RayRectangle := box_11111111001100.half true false

private def pw182 := cornerPower qLo qHi (117/128:ℚ) (8672578755516,8672578755527) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (233894817/256000000:ℚ) (8666400870288,8666400870299) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (232105183/256000000:ℚ) (8561536644146,8561536644158) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (256105183/256000000:ℚ) (10006512935295,10006512935298) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (254105183/256000000:ℚ) (9882941181825,9882941181829) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw157,pw182,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (116519983/128000000:ℚ) (8616251803320,8616251803332) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (117480017/128000000:ℚ) (8729041051131,8729041051142) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (127480017/128000000:ℚ) (9935689548947,9935689548951) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (129480017/128000000:ℚ) (10183882176709,10183882176713) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw187,pw157,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (234641983/256000000:ℚ) (8710320601005,8710320601016) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (235358017/256000000:ℚ) (8752487177669,8752487177680) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (255358017/256000000:ℚ) (9960282327983,9960282327986) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (257358017/256000000:ℚ) (10084208715638,10084208715641) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw187,pw182,![pw192,pw193,pw194,pw195]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw130.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (117/128:ℚ) pw130.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((117/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011000 : CornerCheck form profiles criticalQ box_111111110011000 :=
  cornerCheck_sharp box_111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw173,pw23,pw23] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111111110011001 : RayRectangle := box_11111111001100.half true true

private def pw197 := cornerPower qLo qHi (117748417/128000000:ℚ) (8760670676791,8760670676802) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (116251583/128000000:ℚ) (8584815846215,8584815846227) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (128251583/128000000:ℚ) (10031170217777,10031170217780) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (126251583/128000000:ℚ) (9784368508125,9784368508129) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw157,pw187,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (59061/64000:ℚ) (8804765846651,8804765846662) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (58939/64000:ℚ) (8775956507501,8775956507511) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (63939/64000:ℚ) (9984897538024,9984897538028) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw187,pw187,![pw201,pw202,pw203,pw203]⟩

private def pw204 := cornerPower (2-qHi) (2-qLo) (128/117:ℚ) (10379978839242,10379978839255) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (117/128:ℚ) (59/64:ℚ) pw204.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((117/128:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw204 (B:=(117/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011001 : CornerCheck form profiles criticalQ box_111111110011001 :=
  cornerCheck_sharp box_111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw173,pw23,pw23] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11111111001100 : CornerCheck form profiles criticalQ box_11111111001100 :=
  cornerCheck_split box_11111111001100 true check_111111110011000 check_111111110011001

private def box_11111111001101 : RayRectangle := box_1111111100110.half false true

private def pw205 := cornerPower qLo qHi (118495583/128000000:ℚ) (8848942670550,8848942670560) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (119504417/128000000:ℚ) (8968646141685,8968646141695) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (127504417/128000000:ℚ) (9938703866687,9938703866690) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (129504417/128000000:ℚ) (10186924065775,10186924065780) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw117,pw187,![pw205,pw206,pw207,pw208]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) pw173.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001101 : CornerCheck form profiles criticalQ box_11111111001101 :=
  cornerCheck_sharp box_11111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt37 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw126,pw37,pw42] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_split box_1111111100110 false check_11111111001100 check_11111111001101

private def box_1111111100111 : RayRectangle := box_111111110011.half true true

private def box_11111111001110 : RayRectangle := box_1111111100111.half false false

private def pw209 := cornerPower qLo qHi (119724017/128000000:ℚ) (8994781445506,8994781445515) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (118275983/128000000:ℚ) (8822964712019,8822964712030) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (128275983/128000000:ℚ) (10034195193186,10034195193190) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (126275983/128000000:ℚ) (9787365802057,9787365802062) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw187,pw117,![pw209,pw210,pw211,pw212]⟩

private theorem check_11111111001110 : CornerCheck form profiles criticalQ box_11111111001110 :=
  cornerCheck_sharp box_11111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt38 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw126,pw23,pw37] (by decide +kernel) (gx:=gap17Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11111111001111 : RayRectangle := box_1111111100111.half false true

private def box_111111110011110 : RayRectangle := box_11111111001111.half true false

private def pw213 := cornerPower qLo qHi (119/128:ℚ) (8908720203670,8908720203680) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (237846017/256000000:ℚ) (8899586478644,8899586478654) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (236153983/256000000:ℚ) (8799449024359,8799449024370) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (256153983/256000000:ℚ) (10009535164580,10009535164583) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (254153983/256000000:ℚ) (9885949583998,9885949584002) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw187,pw213,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (238593183/256000000:ℚ) (8943938019114,8943938019124) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (239406817/256000000:ℚ) (8992327568203,8992327568213) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (255406817/256000000:ℚ) (9963299396955,9963299396958) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (257406817/256000000:ℚ) (10087239583638,10087239583641) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw117,pw213,![pw218,pw219,pw220,pw221]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (119/128:ℚ) pw173.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((119/128:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011110 : CornerCheck form profiles criticalQ box_111111110011110 :=
  cornerCheck_sharp box_111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt46 pt44 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw126,pw23,pw23] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_111111110011111 : RayRectangle := box_11111111001111.half true true

private def pw222 := cornerPower qLo qHi (75061/80000:ℚ) (9039307215570,9039307215579) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (74939/80000:ℚ) (9016032034336,9016032034345) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (79939/80000:ℚ) (9987917356450,9987917356453) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw117,pw117,![pw222,pw223,pw224,pw224]⟩

private def pw225 := cornerPower (2-qHi) (2-qLo) (128/119:ℚ) (10307215014260,10307215014271) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (119/128:ℚ) (15/16:ℚ) pw225.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((119/128:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw225 (B:=(119/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011111 : CornerCheck form profiles criticalQ box_111111110011111 :=
  cornerCheck_sharp box_111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw126,pw23,pw23] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11111111001111 : CornerCheck form profiles criticalQ box_11111111001111 :=
  cornerCheck_split box_11111111001111 true check_111111110011110 check_111111110011111

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_split box_1111111100111 false check_11111111001110 check_11111111001111

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 true check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 false check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def box_11111111010 : RayRectangle := box_1111111101.half false false

private def pw226 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (57218349/64000000:ℚ) (8373365549970,8373365549983) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (60781651/64000000:ℚ) (9214780237071,9214780237079) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (62781651/64000000:ℚ) (9699959814623,9699959814628) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (68781651/64000000:ℚ) (11209794026451,11209794026462) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw226,pw43,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (60422383/64000000:ℚ) (9128601932785,9128601932794) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (61577617/64000000:ℚ) (9406772294119,9406772294126) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (63577617/64000000:ℚ) (9895598785426,9895598785430) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (65577617/64000000:ℚ) (10393504770499,10393504770504) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw226,pw117,![pw231,pw232,pw233,pw234]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw126.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw235 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_sharp box_11111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw115,pw37,pw235] (by decide +kernel) (gx:=gap23Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11111111011 : RayRectangle := box_1111111101.half false true

private def pw236 := cornerPower qLo qHi (30397983/32000000:ℚ) (9218220191960,9218220191968) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (31602017/32000000:ℚ) (9803596992793,9803596992798) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (33602017/32000000:ℚ) (10805019726847,10805019726856) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw107,pw117,![pw236,pw237,pw237,pw238]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw115.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111011 : CornerCheck form profiles criticalQ box_11111111011 :=
  cornerCheck_sharp box_11111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt26 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw37,pw37,pw53] (by decide +kernel) (gx:=gap24Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_split box_1111111101 false check_11111111010 check_11111111011

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw239 := cornerPower qLo qHi (60903651/64000000:ℚ) (9244112537529,9244112537537) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (57096349/64000000:ℚ) (8345085996328,8345085996341) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (65096349/64000000:ℚ) (10272868416375,10272868416380) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (59096349/64000000:ℚ) (8813119744323,8813119744334) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw43,pw226,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (30638617/32000000:ℚ) (9334146381990,9334146381997) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (29361383/32000000:ℚ) (8724980224320,8724980224331) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (32361383/32000000:ℚ) (10179583586878,10179583586882) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (30361383/32000000:ℚ) (9200634907604,9200634907612) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw157,pw226,![pw243,pw244,pw245,pw246]⟩

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_sharp box_111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt52 pt38 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw173,pw42,pw131] (by decide +kernel) (gx:=gap13Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw247 := cornerPower qLo qHi (61650817/64000000:ℚ) (9424501887386,9424501887392) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (60349183/64000000:ℚ) (9111079978024,9111079978033) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (64349183/64000000:ℚ) (10086613197398,10086613197401) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (62349183/64000000:ℚ) (9594269920986,9594269920992) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw117,pw226,![pw247,pw248,pw249,pw250]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_sharp box_111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt53 pt48 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw140,pw23,pw37] (by decide +kernel) (gx:=gap16Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def pw251 := cornerPower qLo qHi (31626417/32000000:ℚ) (9815596889802,9815596889807) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (30373583/32000000:ℚ) (9206495292022,9206495292030) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (32373583/32000000:ℚ) (10185666752533,10185666752537) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw117,pw107,![pw251,pw252,pw253,pw252]⟩

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_sharp box_11111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt31 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw140,pw42,pw131] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def box_11111111110000 : RayRectangle := box_1111111111000.half false false

private def box_111111111100000 : RayRectangle := box_11111111110000.half true false

private def pw254 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (241797217/256000000:ℚ) (9135049223012,9135049223021) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (240202783/256000000:ℚ) (9039759524206,9039759524215) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (256202783/256000000:ℚ) (10012557730684,10012557730687) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (254202783/256000000:ℚ) (9888958324089,9888958324093) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw117,pw254,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (120471183/128000000:ℚ) (9083914079485,9083914079494) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (121528817/128000000:ℚ) (9210637420744,9210637420752) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (127528817/128000000:ℚ) (9941718521874,9941718521877) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (129528817/128000000:ℚ) (10189966290116,10189966290121) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw259,pw117,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (242544383/256000000:ℚ) (9179829610713,9179829610721) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (243455617/256000000:ℚ) (9234552499987,9234552499995) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (255455617/256000000:ℚ) (9966316803156,9966316803159) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (257455617/256000000:ℚ) (10090270787777,10090270787780) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw259,pw254,![pw264,pw265,pw266,pw267]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw126.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (121/128:ℚ) pw126.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((121/128:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100000 : CornerCheck form profiles criticalQ box_111111111100000 :=
  cornerCheck_sharp box_111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw140,pw23,pw23] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111111100001 : RayRectangle := box_11111111110000.half true true

private def pw268 := cornerPower qLo qHi (121699617/128000000:ℚ) (9231163014277,9231163014284) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (120300383/128000000:ℚ) (9063510021974,9063510021983) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (128300383/128000000:ℚ) (10037220505199,10037220505202) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (126300383/128000000:ℚ) (9790363434796,9790363434800) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw117,pw259,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (305183/320000:ℚ) (9276116449989,9276116449997) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (304817/320000:ℚ) (9258490459037,9258490459045) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (319817/320000:ℚ) (9990937511887,9990937511890) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw259,pw259,![pw272,pw273,pw274,pw274]⟩

private def pw275 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (121/128:ℚ) (61/64:ℚ) pw275.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((121/128:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw275 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100001 : CornerCheck form profiles criticalQ box_111111111100001 :=
  cornerCheck_sharp box_111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw140,pw23,pw23] (by decide +kernel) (gx:=gap25Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_split box_11111111110000 true check_111111111100000 check_111111111100001

private def box_11111111110001 : RayRectangle := box_1111111111000.half false true

private def pw276 := cornerPower qLo qHi (122446783/128000000:ℚ) (9321150432254,9321150432262) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (123553217/128000000:ℚ) (9454998308958,9454998308965) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (127553217/128000000:ℚ) (9944733514481,9944733514484) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (129553217/128000000:ℚ) (10193008849706,10193008849710) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw226,pw259,![pw276,pw277,pw278,pw279]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw140.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_sharp box_11111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt60 pt50 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw37,pw42] (by decide +kernel) (gx:=gap28Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 false check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def box_11111111110010 : RayRectangle := box_1111111111001.half false false

private def pw280 := cornerPower qLo qHi (123675217/128000000:ℚ) (9469800009406,9469800009413) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (122324783/128000000:ℚ) (9306434954577,9306434954584) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (128324783/128000000:ℚ) (10040246153788,10040246153791) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (126324783/128000000:ℚ) (9793361406313,9793361406317) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw259,pw226,![pw280,pw281,pw282,pw283]⟩

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_sharp box_11111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt54 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw37] (by decide +kernel) (gx:=gap25Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half false true

private def box_111111111100110 : RayRectangle := box_11111111110011.half true false

private def box_1111111111001100 : RayRectangle := box_111111111100110.half false false

private def pw284 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (245748417/256000000:ℚ) (9372773584152,9372773584160) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (244251583/256000000:ℚ) (9282451282390,9282451282398) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (256251583/256000000:ℚ) (10015580633583,10015580633586) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (254251583/256000000:ℚ) (9891967402071,9891967402075) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw259,pw284,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (244519983/256000000:ℚ) (9298623379193,9298623379201) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (245480017/256000000:ℚ) (9356553984673,9356553984680) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (255480017/256000000:ℚ) (9967825632709,9967825632712) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (257480017/256000000:ℚ) (10091786515890,10091786515894) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw284,pw259,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (123061/128000:ℚ) (9395366719747,9395366719754) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (122939/128000:ℚ) (9380608086009,9380608086016) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (127939/128000:ℚ) (9992447715977,9992447715980) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw284,pw284,![pw293,pw294,pw295,pw295]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (123/128:ℚ) pw140.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111001100 : CornerCheck form profiles criticalQ box_1111111111001100 :=
  cornerCheck_sharp box_1111111111001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw23] (by decide +kernel) (gx:=gap29Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1111111111001101 : RayRectangle := box_111111111100110.half false true

private def pw296 := cornerPower qLo qHi (246495583/256000000:ℚ) (9417979924731,9417979924738) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (247504417/256000000:ℚ) (9479145432337,9479145432344) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (255504417/256000000:ℚ) (9969334546559,9969334546562) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (257504417/256000000:ℚ) (10093302328028,10093302328032) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw226,pw284,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (31/32:ℚ) pw300.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111001101 : CornerCheck form profiles criticalQ box_1111111111001101 :=
  cornerCheck_sharp box_1111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt61 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw37,pw23] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_split box_111111111100110 false check_1111111111001100 check_1111111111001101

private def box_111111111100111 : RayRectangle := box_11111111110011.half true true

private def box_1111111111001110 : RayRectangle := box_111111111100111.half false false

private def pw301 := cornerPower qLo qHi (247724017/256000000:ℚ) (9492479118642,9492479118648) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (246275983/256000000:ℚ) (9404684973328,9404684973335) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (256275983/256000000:ℚ) (10017092211321,10017092211325) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (254275983/256000000:ℚ) (9893472067762,9893472067766) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw284,pw226,![pw301,pw302,pw303,pw304]⟩

private theorem check_1111111111001110 : CornerCheck form profiles criticalQ box_1111111111001110 :=
  cornerCheck_sharp box_1111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt62 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw37] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111111111001111 : RayRectangle := box_111111111100111.half false true

private def box_11111111110011110 : RayRectangle := box_1111111111001111.half true false

private def pw305 := cornerPower qLo qHi (247/256:ℚ) (9448544411521,9448544411527) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (493846017/512000000:ℚ) (9443876849144,9443876849151) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (492153983/512000000:ℚ) (9392643682377,9392643682384) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (512153983/512000000:ℚ) (10004767163044,10004767163047) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (510153983/512000000:ℚ) (9942914438864,9942914438867) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw284,pw305,![pw306,pw307,pw308,pw309]⟩

private def pw310 := cornerPower qLo qHi (494593183/512000000:ℚ) (9466533042861,9466533042868) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (495406817/512000000:ℚ) (9491227516368,9491227516375) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (511406817/512000000:ℚ) (9981643473131,9981643473134) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (513406817/512000000:ℚ) (10043584832908,10043584832911) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw226,pw305,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (247/256:ℚ) pw300.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((247/256:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011110 : CornerCheck form profiles criticalQ box_11111111110011110 :=
  cornerCheck_sharp box_11111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt68 pt66 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw23] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11111111110011111 : RayRectangle := box_1111111111001111.half true true

private def pw315 := cornerPower qLo qHi (155061/160000:ℚ) (9515178243297,9515178243303) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (154939/160000:ℚ) (9503315279434,9503315279441) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (159939/160000:ℚ) (9993958004309,9993958004312) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw226,pw226,![pw315,pw316,pw317,pw317]⟩

private def pw318 := cornerPower (2-qHi) (2-qLo) (256/247:ℚ) (10149646880844,10149646880851) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (247/256:ℚ) (31/32:ℚ) pw318.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((247/256:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw318 (B:=(247/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011111 : CornerCheck form profiles criticalQ box_11111111110011111 :=
  cornerCheck_sharp box_11111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt67 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw115,pw23,pw23] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111111111001111 : CornerCheck form profiles criticalQ box_1111111111001111 :=
  cornerCheck_split box_1111111111001111 true check_11111111110011110 check_11111111110011111

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_split box_111111111100111 false check_1111111111001110 check_1111111111001111

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 true check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 false check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def pw319 := cornerPower qLo qHi (62397983/64000000:ℚ) (9606174646226,9606174646232) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (63602017/64000000:ℚ) (9901618770225,9901618770229) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (65602017/64000000:ℚ) (10399634798581,10399634798587) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw107,pw226,![pw319,pw320,pw320,pw321]⟩

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt70 pt51 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw37,pw37,pw24] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw322 := cornerPower qLo qHi (63626417/64000000:ℚ) (9907640106135,9907640106139) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (62373583/64000000:ℚ) (9600221602560,9600221602565) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (64373583/64000000:ℚ) (10092675802865,10092675802869) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw226,pw107,![pw322,pw323,pw324,pw323]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt70 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw131,pw23,pw37] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def box_111111111111000 : RayRectangle := box_11111111111100.half true false

private def box_1111111111110000 : RayRectangle := box_111111111111000.half false false

private def box_11111111111100000 : RayRectangle := box_1111111111110000.half true false

private def pw325 := cornerPower qLo qHi (249/256:ℚ) (9570091093206,9570091093212) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (497797217/512000000:ℚ) (9563915402532,9563915402538) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (496202783/512000000:ℚ) (9515408719642,9515408719648) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (512202783/512000000:ℚ) (10006278138284,10006278138287) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (510202783/512000000:ℚ) (9944421959911,9944421959915) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw226,pw325,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (248471183/256000000:ℚ) (9537897370857,9537897370864) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (249528817/256000000:ℚ) (9602324835391,9602324835397) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (255528817/256000000:ℚ) (9970843544703,9970843544706) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (257528817/256000000:ℚ) (10094818224188,10094818224192) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw330,pw226,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (498544383/512000000:ℚ) (9586677376755,9586677376761) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (499455617/512000000:ℚ) (9614464605906,9614464605912) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (511455617/512000000:ℚ) (9983153158600,9983153158603) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (513455617/512000000:ℚ) (10045097969062,10045097969065) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw330,pw325,![pw335,pw336,pw337,pw338]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw115.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (249/256:ℚ) pw115.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((249/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100000 : CornerCheck form profiles criticalQ box_11111111111100000 :=
  cornerCheck_sharp box_11111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw23,pw23] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111111111100001 : RayRectangle := box_1111111111110000.half true true

private def pw339 := cornerPower qLo qHi (249699617/256000000:ℚ) (9612744397622,9612744397628) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (248300383/256000000:ℚ) (9527507835102,9527507835108) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (256300383/256000000:ℚ) (10018603873248,10018603873252) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (254300383/256000000:ℚ) (9894976817917,9894976817921) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw226,pw330,![pw339,pw340,pw341,pw342]⟩

private def pw343 := cornerPower qLo qHi (625183/640000:ℚ) (9635549161360,9635549161366) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (624817/640000:ℚ) (9626610036303,9626610036309) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (639817/640000:ℚ) (9995468376880,9995468376884) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw330,pw330,![pw343,pw344,pw345,pw345]⟩

private def pw346 := cornerPower (2-qHi) (2-qLo) (256/249:ℚ) (10115731841170,10115731841176) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (249/256:ℚ) (125/128:ℚ) pw346.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((249/256:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw346 (B:=(249/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100001 : CornerCheck form profiles criticalQ box_11111111111100001 :=
  cornerCheck_sharp box_11111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt76 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw23,pw23] (by decide +kernel) (gx:=gap33Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1111111111110000 : CornerCheck form profiles criticalQ box_1111111111110000 :=
  cornerCheck_split box_1111111111110000 true check_11111111111100000 check_11111111111100001

private def box_1111111111110001 : RayRectangle := box_111111111111000.half false true

private def pw347 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (124422383/128000000:ℚ) (9560636488835,9560636488841) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (125577617/128000000:ℚ) (9701712613280,9701712613285) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (127577617/128000000:ℚ) (9947748844482,9947748844485) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (129577617/128000000:ℚ) (10196051744517,10196051744522) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw347,pw226,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (250446783/256000000:ℚ) (9658373862265,9658373862270) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (251553217/256000000:ℚ) (9726090209349,9726090209354) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (255553217/256000000:ℚ) (9972352627138,9972352627141) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (257553217/256000000:ℚ) (10096334204366,10096334204370) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw347,pw330,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw356.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw356 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110001 : CornerCheck form profiles criticalQ box_1111111111110001 :=
  cornerCheck_sharp box_1111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw37,pw23] (by decide +kernel) (gx:=gap36Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_split box_111111111111000 false check_1111111111110000 check_1111111111110001

private def box_111111111111001 : RayRectangle := box_11111111111100.half true true

private def box_1111111111110010 : RayRectangle := box_111111111111001.half false false

private def pw357 := cornerPower qLo qHi (125650817/128000000:ℚ) (9710677406384,9710677406389) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (124349183/128000000:ℚ) (9551723084226,9551723084231) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (128349183/128000000:ℚ) (10043272138928,10043272138931) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (126349183/128000000:ℚ) (9796359716582,9796359716586) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw226,pw347,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (251675217/256000000:ℚ) (9733567578740,9733567578745) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (250324783/256000000:ℚ) (9650917869262,9650917869268) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (256324783/256000000:ℚ) (10020115619361,10020115619364) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (254324783/256000000:ℚ) (9896481652530,9896481652534) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw330,pw347,![pw361,pw362,pw363,pw364]⟩

private theorem check_1111111111110010 : CornerCheck form profiles criticalQ box_1111111111110010 :=
  cornerCheck_sharp box_1111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt80 pt77 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw23,pw37] (by decide +kernel) (gx:=gap33Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111111111110011 : RayRectangle := box_111111111111001.half false true

private def box_11111111111100110 : RayRectangle := box_1111111111110011.half true false

private def box_111111111111001100 : RayRectangle := box_11111111111100110.half false false

private def pw365 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (501748417/512000000:ℚ) (9684512602546,9684512602551) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (500251583/512000000:ℚ) (9638761124711,9638761124717) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (512251583/512000000:ℚ) (10007789197736,10007789197739) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (510251583/512000000:ℚ) (9945929565308,9945929565311) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw330,pw365,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (500519983/512000000:ℚ) (9646959020439,9646959020445) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (501480017/512000000:ℚ) (9676302940076,9676302940082) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (511480017/512000000:ℚ) (9983908032933,9983908032936) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (513480017/512000000:ℚ) (10045854568686,10045854568690) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw365,pw330,![pw370,pw371,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (251061/256000:ℚ) (9695943818018,9695943818023) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (250939/256000:ℚ) (9688477131393,9688477131398) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (255939/256000:ℚ) (9996223594755,9996223594758) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw365,pw365,![pw374,pw375,pw376,pw376]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (251/256:ℚ) pw356.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw356 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111001100 : CornerCheck form profiles criticalQ box_111111111111001100 :=
  cornerCheck_sharp box_111111111111001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw23,pw23] (by decide +kernel) (gx:=gap37Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111111111111001101 : RayRectangle := box_11111111111100110.half false true

private def pw377 := cornerPower qLo qHi (502495583/512000000:ℚ) (9707380009632,9707380009637) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (503504417/512000000:ℚ) (9738287472510,9738287472515) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (511504417/512000000:ℚ) (9984662928332,9984662928335) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (513504417/512000000:ℚ) (10046611189343,10046611189346) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw347,pw365,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (63/64:ℚ) pw381.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw381 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111001101 : CornerCheck form profiles criticalQ box_111111111111001101 :=
  cornerCheck_sharp box_111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt79 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw37,pw23] (by decide +kernel) (gx:=gap38Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11111111111100110 : CornerCheck form profiles criticalQ box_11111111111100110 :=
  cornerCheck_split box_11111111111100110 false check_111111111111001100 check_111111111111001101

private def box_11111111111100111 : RayRectangle := box_1111111111110011.half true true

private def box_111111111111001110 : RayRectangle := box_11111111111100111.half false false

private def pw382 := cornerPower qLo qHi (503724017/512000000:ℚ) (9745020122332,9745020122337) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (502275983/512000000:ℚ) (9700656971238,9700656971243) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (512275983/512000000:ℚ) (10008544759041,10008544759044) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (510275983/512000000:ℚ) (9946683399636,9946683399640) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw365,pw347,![pw382,pw383,pw384,pw385]⟩

private theorem check_111111111111001110 : CornerCheck form profiles criticalQ box_111111111111001110 :=
  cornerCheck_sharp box_111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt81 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw23,pw37] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111111111001111 : RayRectangle := box_11111111111100111.half false true

private def box_1111111111110011110 : RayRectangle := box_111111111111001111.half true false

private def pw386 := cornerPower qLo qHi (503/512:ℚ) (9722829208411,9722829208416) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (1005846017/1024000000:ℚ) (9720470539402,9720470539407) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1004153983/1024000000:ℚ) (9694566345366,9694566345371) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (1024153983/1024000000:ℚ) (10002383476703,10002383476706) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (1022153983/1024000000:ℚ) (9971442142470,9971442142473) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw365,pw386,![pw387,pw388,pw389,pw390]⟩

private def pw391 := cornerPower qLo qHi (1006593183/1024000000:ℚ) (9731917395312,9731917395316) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (1007406817/1024000000:ℚ) (9744388219562,9744388219567) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (1023406817/1024000000:ℚ) (9990820180603,9990820180606) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (1025406817/1024000000:ℚ) (10021783671753,10021783671757) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw347,pw386,![pw391,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (503/512:ℚ) pw381.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((503/512:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw381 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011110 : CornerCheck form profiles criticalQ box_1111111111110011110 :=
  cornerCheck_sharp box_1111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt87 pt85 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw23,pw23] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111111110011111 : RayRectangle := box_111111111111001111.half true true

private def pw396 := cornerPower qLo qHi (315061/320000:ℚ) (9756477635493,9756477635498) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (314939/320000:ℚ) (9750490376619,9750490376624) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (319939/320000:ℚ) (9996978833688,9996978833691) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw347,pw347,![pw396,pw397,pw398,pw398]⟩

private def pw399 := cornerPower (2-qHi) (2-qLo) (512/503:ℚ) (10073876186261,10073876186266) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (503/512:ℚ) (63/64:ℚ) pw399.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((503/512:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw399 (B:=(503/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011111 : CornerCheck form profiles criticalQ box_1111111111110011111 :=
  cornerCheck_sharp box_1111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt86 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw131,pw23,pw23] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_111111111111001111 : CornerCheck form profiles criticalQ box_111111111111001111 :=
  cornerCheck_split box_111111111111001111 true check_1111111111110011110 check_1111111111110011111

private theorem check_11111111111100111 : CornerCheck form profiles criticalQ box_11111111111100111 :=
  cornerCheck_split box_11111111111100111 false check_111111111111001110 check_111111111111001111

private theorem check_1111111111110011 : CornerCheck form profiles criticalQ box_1111111111110011 :=
  cornerCheck_split box_1111111111110011 true check_11111111111100110 check_11111111111100111

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_split box_111111111111001 false check_1111111111110010 check_1111111111110011

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 true check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw400 := cornerPower qLo qHi (126397983/128000000:ℚ) (9802357353265,9802357353270) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (127602017/128000000:ℚ) (9950764511850,9950764511853) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (129602017/128000000:ℚ) (10199094974525,10199094974529) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw107,pw347,![pw400,pw401,pw401,pw402]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw131.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw115.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt89 pt71 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw42] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw403 := cornerPower qLo qHi (127626417/128000000:ℚ) (9953780516558,9953780516561) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (126373583/128000000:ℚ) (9799358365575,9799358365579) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (128373583/128000000:ℚ) (10046298460591,10046298460594) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw347,pw107,![pw403,pw404,pw405,pw404]⟩

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt72 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap42Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half true false

private def box_111111111111110000 : RayRectangle := box_11111111111111000.half false false

private def box_1111111111111100000 : RayRectangle := box_111111111111110000.half true false

private def pw406 := cornerPower qLo qHi (505/512:ℚ) (9784174064243,9784174064248) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (1009797217/1024000000:ℚ) (9781060715097,9781060715101) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (1008202783/1024000000:ℚ) (9756593943451,9756593943456) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (1024202783/1024000000:ℚ) (10003138887362,10003138887365) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (1022202783/1024000000:ℚ) (9972196689869,9972196689872) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw347,pw406,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (504471183/512000000:ℚ) (9767940116693,9767940116698) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (505528817/512000000:ℚ) (9800417958957,9800417958961) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (511528817/512000000:ℚ) (9985417844796,9985417844799) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (513528817/512000000:ℚ) (10047367831030,10047367831033) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw411,pw347,![pw412,pw413,pw414,pw415]⟩

private def pw416 := cornerPower qLo qHi (1010544383/1024000000:ℚ) (9792533843246,9792533843251) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1011455617/1024000000:ℚ) (9806533039650,9806533039654) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (1023455617/1024000000:ℚ) (9991575268844,9991575268847) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (1025455617/1024000000:ℚ) (10022539622817,10022539622820) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw411,pw406,![pw416,pw417,pw418,pw419]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw131.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (505/512:ℚ) pw131.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((505/512:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111100000 :=
  cornerCheck_sharp box_1111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111111111100001 : RayRectangle := box_111111111111110000.half true true

private def pw420 := cornerPower qLo qHi (505699617/512000000:ℚ) (9805666619077,9805666619081) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (504300383/512000000:ℚ) (9762698919826,9762698919831) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (512300383/512000000:ℚ) (10009300341398,10009300341401) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (510300383/512000000:ℚ) (9947437255051,9947437255054) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw347,pw411,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (1265183/1280000:ℚ) (9817150387171,9817150387175) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (1264817/1280000:ℚ) (9812649528003,9812649528007) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (1279817/1280000:ℚ) (9997734093679,9997734093683) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw411,pw411,![pw424,pw425,pw426,pw426]⟩

private def pw427 := cornerPower (2-qHi) (2-qLo) (512/505:ℚ) (10057298405635,10057298405639) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (505/512:ℚ) (253/256:ℚ) pw427.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((505/512:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw427 (B:=(505/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111100001 :=
  cornerCheck_sharp box_1111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt95 pt94 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap43Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111111111110000 : CornerCheck form profiles criticalQ box_111111111111110000 :=
  cornerCheck_split box_111111111111110000 true check_1111111111111100000 check_1111111111111100001

private def box_111111111111110001 : RayRectangle := box_11111111111111000.half false true

private def pw428 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (252422383/256000000:ℚ) (9779407564405,9779407564410) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (253577617/256000000:ℚ) (9850439592380,9850439592384) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (255577617/256000000:ℚ) (9973861793860,9973861793863) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (257577617/256000000:ℚ) (10097850268559,10097850268563) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw428,pw347,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (506446783/512000000:ℚ) (9828639115246,9828639115250) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (507553217/512000000:ℚ) (9862694156552,9862694156555) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (511553217/512000000:ℚ) (9986172782324,9986172782327) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (513553217/512000000:ℚ) (10048124493747,10048124493750) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw428,pw411,![pw433,pw434,pw435,pw436]⟩

private def pw437 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw437.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw437 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110001 : CornerCheck form profiles criticalQ box_111111111111110001 :=
  cornerCheck_sharp box_111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap46Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_split box_11111111111111000 false check_111111111111110000 check_111111111111110001

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half true true

private def box_111111111111110010 : RayRectangle := box_11111111111111001.half false false

private def pw438 := cornerPower qLo qHi (253650817/256000000:ℚ) (9854946840155,9854946840159) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (252349183/256000000:ℚ) (9774913100285,9774913100289) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (256349183/256000000:ℚ) (10021627449655,10021627449658) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (254349183/256000000:ℚ) (9897986571600,9897986571604) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw347,pw428,![pw438,pw439,pw440,pw441]⟩

private def pw442 := cornerPower qLo qHi (507675217/512000000:ℚ) (9866451867183,9866451867187) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (506324783/512000000:ℚ) (9824886726772,9824886726776) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (512324783/512000000:ℚ) (10010055944806,10010055944809) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (510324783/512000000:ℚ) (9948191131550,9948191131554) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw411,pw428,![pw442,pw443,pw444,pw445]⟩

private theorem check_111111111111110010 : CornerCheck form profiles criticalQ box_111111111111110010 :=
  cornerCheck_sharp box_111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt99 pt96 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap43Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111111111110011 : RayRectangle := box_11111111111111001.half false true

private def box_1111111111111100110 : RayRectangle := box_111111111111110011.half true false

private def box_11111111111111001100 : RayRectangle := box_1111111111111100110.half false false

private def pw446 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (1013748417/1024000000:ℚ) (9841789733471,9841789733475) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (1012251583/1024000000:ℚ) (9818767423787,9818767423791) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (1024251583/1024000000:ℚ) (10003894319075,10003894319078) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (1022251583/1024000000:ℚ) (9972951258339,9972951258343) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw411,pw446,![pw447,pw448,pw449,pw450]⟩

private def pw451 := cornerPower qLo qHi (1012519983/1024000000:ℚ) (9822894131306,9822894131310) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (1013480017/1024000000:ℚ) (9837660097567,9837660097571) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (1023480017/1024000000:ℚ) (9991952820863,9991952820866) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1025480017/1024000000:ℚ) (10022917606240,10022917606243) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw446,pw411,![pw451,pw452,pw453,pw454]⟩

private def pw455 := cornerPower qLo qHi (507061/512000:ℚ) (9847538792862,9847538792866) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (506939/512000:ℚ) (9843783742640,9843783742644) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (511939/512000:ℚ) (9998111731572,9998111731575) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw446,pw446,![pw455,pw456,pw457,pw457]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (507/512:ℚ) pw437.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw437 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111001100 : CornerCheck form profiles criticalQ box_11111111111111001100 :=
  cornerCheck_sharp box_11111111111111001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap47Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_11111111111111001101 : RayRectangle := box_1111111111111100110.half false true

private def pw458 := cornerPower qLo qHi (1014495583/1024000000:ℚ) (9853289091245,9853289091249) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (1015504417/1024000000:ℚ) (9868823547087,9868823547091) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (1023504417/1024000000:ℚ) (9992330378147,9992330378150) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (1025504417/1024000000:ℚ) (10023295594924,10023295594927) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw428,pw446,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (127/128:ℚ) pw462.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw462 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111001101 : CornerCheck form profiles criticalQ box_11111111111111001101 :=
  cornerCheck_sharp box_11111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt103 pt98 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap48Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111100110 :=
  cornerCheck_split box_1111111111111100110 false check_11111111111111001100 check_11111111111111001101

private def box_1111111111111100111 : RayRectangle := box_111111111111110011.half true true

private def box_11111111111111001110 : RayRectangle := box_1111111111111100111.half false false

private def pw463 := cornerPower qLo qHi (1015724017/1024000000:ℚ) (9872206238346,9872206238350) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (1014275983/1024000000:ℚ) (9849908793977,9849908793981) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (1024275983/1024000000:ℚ) (10004272042828,10004272042831) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (1022275983/1024000000:ℚ) (9973328550477,9973328550480) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw446,pw428,![pw463,pw464,pw465,pw466]⟩

private theorem check_11111111111111001110 : CornerCheck form profiles criticalQ box_11111111111111001110 :=
  cornerCheck_sharp box_11111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt100 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11111111111111001111 : RayRectangle := box_1111111111111100111.half false true

private def box_111111111111110011110 : RayRectangle := box_11111111111111001111.half true false

private def pw467 := cornerPower qLo qHi (1015/1024:ℚ) (9861055190182,9861055190186) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (2029846017/2048000000:ℚ) (9859869668546,9859869668550) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (2028153983/2048000000:ℚ) (9846846092540,9846846092544) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (2048153983/2048000000:ℚ) (10001191712145,10001191712148) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (2046153983/2048000000:ℚ) (9985717303406,9985717303409) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw446,pw467,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (2030593183/2048000000:ℚ) (9865622622845,9865622622848) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (2031406817/2048000000:ℚ) (9871888769367,9871888769371) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (2047406817/2048000000:ℚ) (9995409701357,9995409701360) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (2049406817/2048000000:ℚ) (10010889649078,10010889649082) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw428,pw467,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (1015/1024:ℚ) pw462.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((1015/1024:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw462 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011110 : CornerCheck form profiles criticalQ box_111111111111110011110 :=
  cornerCheck_sharp box_111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt106 pt104 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_111111111111110011111 : RayRectangle := box_11111111111111001111.half true true

private def pw477 := cornerPower qLo qHi (635061/640000:ℚ) (9877961847690,9877961847694) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (634939/640000:ℚ) (9874954342951,9874954342955) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (639939/640000:ℚ) (9998489374729,9998489374732) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw428,pw428,![pw477,pw478,pw479,pw479]⟩

private def pw480 := cornerPower (2-qHi) (2-qLo) (1024/1015:ℚ) (10036706357447,10036706357451) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (1015/1024:ℚ) (127/128:ℚ) pw480.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1015/1024:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw480 (B:=(1015/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011111 : CornerCheck form profiles criticalQ box_111111111111110011111 :=
  cornerCheck_sharp box_111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt105 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap48Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_11111111111111001111 : CornerCheck form profiles criticalQ box_11111111111111001111 :=
  cornerCheck_split box_11111111111111001111 true check_111111111111110011110 check_111111111111110011111

private theorem check_1111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111100111 :=
  cornerCheck_split box_1111111111111100111 false check_11111111111111001110 check_11111111111111001111

private theorem check_111111111111110011 : CornerCheck form profiles criticalQ box_111111111111110011 :=
  cornerCheck_split box_111111111111110011 true check_1111111111111100110 check_1111111111111100111

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_split box_11111111111111001 false check_111111111111110010 check_111111111111110011

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 true check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def pw481 := cornerPower qLo qHi (254397983/256000000:ℚ) (9900996663093,9900996663097) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (255602017/256000000:ℚ) (9975371044866,9975371044869) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (257602017/256000000:ℚ) (10099366416764,10099366416767) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw107,pw428,![pw481,pw482,pw482,pw483]⟩

private def pw484 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw484.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw484 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw131.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt108 pt90 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw485 := cornerPower qLo qHi (255626417/256000000:ℚ) (9976880380152,9976880380155) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (254373583/256000000:ℚ) (9899491575122,9899491575126) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (256373583/256000000:ℚ) (10023139364127,10023139364130) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw428,pw107,![pw485,pw486,pw487,pw486]⟩

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt91 pt108 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap52Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def box_111111111111111100 : RayRectangle := box_11111111111111110.half false false

private def box_1111111111111111000 : RayRectangle := box_111111111111111100.half true false

private def box_11111111111111110000 : RayRectangle := box_1111111111111111000.half false false

private def box_111111111111111100000 : RayRectangle := box_11111111111111110000.half true false

private def pw488 := cornerPower qLo qHi (1017/1024:ℚ) (9891869786718,9891869786722) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (2033797217/2048000000:ℚ) (9890306763918,9890306763921) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (2032202783/2048000000:ℚ) (9878020267810,9878020267814) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (2048202783/2048000000:ℚ) (10001569398233,10001569398236) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (2046202783/2048000000:ℚ) (9986094773715,9986094773718) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw428,pw488,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (1016471183/1024000000:ℚ) (9883718695025,9883718695029) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (1017528817/1024000000:ℚ) (9900023358084,9900023358088) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (1023528817/1024000000:ℚ) (9992707940696,9992707940699) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (1025528817/1024000000:ℚ) (10023673588869,10023673588872) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw493,pw428,![pw494,pw495,pw496,pw497]⟩

private def pw498 := cornerPower qLo qHi (2034544383/2048000000:ℚ) (9896066265025,9896066265029) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (2035455617/2048000000:ℚ) (9903092152948,9903092152952) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (2047455617/2048000000:ℚ) (9995787306844,9995787306847) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (2049455617/2048000000:ℚ) (10011267470290,10011267470293) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw493,pw488,![pw498,pw499,pw500,pw501]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (509/512:ℚ) pw484.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw484 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1017/1024:ℚ) pw484.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1017/1024:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw484 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100000 : CornerCheck form profiles criticalQ box_111111111111111100000 :=
  cornerCheck_sharp box_111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_111111111111111100001 : RayRectangle := box_11111111111111110000.half true true

private def pw502 := cornerPower qLo qHi (1017699617/1024000000:ℚ) (9902657369667,9902657369670) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (1016300383/1024000000:ℚ) (9881086543915,9881086543919) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (1024300383/1024000000:ℚ) (10004649771843,10004649771846) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (1022300383/1024000000:ℚ) (9973705847882,9973705847885) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw428,pw493,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (2545183/2560000:ℚ) (9908419523679,9908419523682) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (2544817/2560000:ℚ) (9906161298826,9906161298830) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (2559817/2560000:ℚ) (9998867023150,9998867023153) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw493,pw493,![pw506,pw507,pw508,pw508]⟩

private def pw509 := cornerPower (2-qHi) (2-qLo) (1024/1017:ℚ) (10028509684893,10028509684897) (by decide +kernel)

private def gap55Cap : ℚ := cornerBlendUpper qHi (1017/1024:ℚ) (509/512:ℚ) pw509.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1017/1024:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw509 (B:=(1017/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100001 : CornerCheck form profiles criticalQ box_111111111111111100001 :=
  cornerCheck_sharp box_111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt114 pt113 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap53Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_11111111111111110000 : CornerCheck form profiles criticalQ box_11111111111111110000 :=
  cornerCheck_split box_11111111111111110000 true check_111111111111111100000 check_111111111111111100001

private def box_11111111111111110001 : RayRectangle := box_1111111111111111000.half false true

private def pw510 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (508422383/512000000:ℚ) (9889476780163,9889476780167) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (509577617/512000000:ℚ) (9925115823801,9925115823805) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (511577617/512000000:ℚ) (9986927740917,9986927740920) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (513577617/512000000:ℚ) (10048881177495,10048881177498) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw510,pw428,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (1018446783/1024000000:ℚ) (9914182914685,9914182914688) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (1019553217/1024000000:ℚ) (9931259500515,9931259500519) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (1023553217/1024000000:ℚ) (9993085508510,9993085508513) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (1025553217/1024000000:ℚ) (10024051588075,10024051588078) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw510,pw493,![pw515,pw516,pw517,pw518]⟩

private def pw519 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap56Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (255/256:ℚ) pw519.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw519 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110001 : CornerCheck form profiles criticalQ box_11111111111111110001 :=
  cornerCheck_sharp box_11111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap56Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_1111111111111111000 : CornerCheck form profiles criticalQ box_1111111111111111000 :=
  cornerCheck_split box_1111111111111111000 false check_11111111111111110000 check_11111111111111110001

private def box_1111111111111111001 : RayRectangle := box_111111111111111100.half true true

private def box_11111111111111110010 : RayRectangle := box_1111111111111111001.half false false

private def pw520 := cornerPower qLo qHi (509650817/512000000:ℚ) (9927375642295,9927375642299) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (508349183/512000000:ℚ) (9887220149750,9887220149754) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (512349183/512000000:ℚ) (10010811569265,10010811569268) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (510349183/512000000:ℚ) (9948945029136,9948945029139) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw428,pw510,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (1019675217/1024000000:ℚ) (9933143099519,9933143099522) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (1018324783/1024000000:ℚ) (9912300643507,9912300643511) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (1024324783/1024000000:ℚ) (10005027506123,10005027506126) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (1022324783/1024000000:ℚ) (9974083150554,9974083150557) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw493,pw510,![pw524,pw525,pw526,pw527]⟩

private theorem check_11111111111111110010 : CornerCheck form profiles criticalQ box_11111111111111110010 :=
  cornerCheck_sharp box_11111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap53Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11111111111111110011 : RayRectangle := box_1111111111111111001.half false true

private def box_111111111111111100110 : RayRectangle := box_11111111111111110011.half true false

private def box_1111111111111111001100 : RayRectangle := box_111111111111111100110.half false false

private def pw528 := cornerPower qLo qHi (1019/1024:ℚ) (9922719851816,9922719851820) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (2037748417/2048000000:ℚ) (9920778469129,9920778469132) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (2036251583/2048000000:ℚ) (9909230795688,9909230795692) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (2048251583/2048000000:ℚ) (10001947089585,10001947089588) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (2046251583/2048000000:ℚ) (9986472249290,9986472249293) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw493,pw528,![pw529,pw530,pw531,pw532]⟩

private def pw533 := cornerPower qLo qHi (2036519983/2048000000:ℚ) (9911301064569,9911301064573) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (2037480017/2048000000:ℚ) (9918707469795,9918707469798) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (2047480017/2048000000:ℚ) (9995976111561,9995976111565) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (2049480017/2048000000:ℚ) (10011456382869,10011456382872) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw528,pw493,![pw533,pw534,pw535,pw536]⟩

private def pw537 := cornerPower qLo qHi (1019061/1024000:ℚ) (9923661335887,9923661335891) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (1018939/1024000:ℚ) (9921778400713,9921778400717) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (1023939/1024000:ℚ) (9999055849334,9999055849337) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw528,pw528,![pw537,pw538,pw539,pw539]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (1019/1024:ℚ) pw519.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((1019/1024:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw519 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111001100 : CornerCheck form profiles criticalQ box_1111111111111111001100 :=
  cornerCheck_sharp box_1111111111111111001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt120 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap57Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private def box_1111111111111111001101 : RayRectangle := box_111111111111111100110.half false true

private def pw540 := cornerPower qLo qHi (2038495583/2048000000:ℚ) (9926544511769,9926544511773) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (2039504417/2048000000:ℚ) (9934331865015,9934331865019) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (2047504417/2048000000:ℚ) (9996164917595,9996164917598) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (2049504417/2048000000:ℚ) (10011645296763,10011645296766) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw510,pw528,![pw540,pw541,pw542,pw543]⟩

private def pw544 := cornerPower (2-qHi) (2-qLo) (1024/1019:ℚ) (10020335790094,10020335790098) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (255/256:ℚ) pw544.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw544 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111001101 : CornerCheck form profiles criticalQ box_1111111111111111001101 :=
  cornerCheck_sharp box_1111111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt117 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap58Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_111111111111111100110 : CornerCheck form profiles criticalQ box_111111111111111100110 :=
  cornerCheck_split box_111111111111111100110 false check_1111111111111111001100 check_1111111111111111001101

private def box_111111111111111100111 : RayRectangle := box_11111111111111110011.half true true

private def box_1111111111111111001110 : RayRectangle := box_111111111111111100111.half false false

private def pw545 := cornerPower qLo qHi (2039724017/2048000000:ℚ) (9936027291712,9936027291716) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (2038275983/2048000000:ℚ) (9924849682472,9924849682476) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (2048275983/2048000000:ℚ) (10002135937235,10002135937238) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (2046275983/2048000000:ℚ) (9986660989052,9986660989056) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw528,pw510,![pw545,pw546,pw547,pw548]⟩

private theorem check_1111111111111111001110 : CornerCheck form profiles criticalQ box_1111111111111111001110 :=
  cornerCheck_sharp box_1111111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt119 pt122 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_1111111111111111001111 : RayRectangle := box_111111111111111100111.half false true

private def box_11111111111111110011110 : RayRectangle := box_1111111111111111001111.half true false

private def pw549 := cornerPower qLo qHi (2039/2048:ℚ) (9930437906664,9930437906667) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (4077846017/4096000000:ℚ) (9929843603352,9929843603356) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (4076153983/4096000000:ℚ) (9923313997740,9923313997743) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (4096153983/4096000000:ℚ) (10000595849521,10000595849524) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (4094153983/4096000000:ℚ) (9992857709922,9992857709925) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw528,pw549,![pw550,pw551,pw552,pw553]⟩

private def pw554 := cornerPower qLo qHi (4078593183/4096000000:ℚ) (9932727441956,9932727441959) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (4079406817/4096000000:ℚ) (9935868178788,9935868178792) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (4095406817/4096000000:ℚ) (9997704753448,9997704753451) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (4097406817/4096000000:ℚ) (10005444277761,10005444277764) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw510,pw549,![pw554,pw555,pw556,pw557]⟩

private def pw558 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (2039/2048:ℚ) pw544.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((2039/2048:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw544 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110011110 : CornerCheck form profiles criticalQ box_11111111111111110011110 :=
  cornerCheck_sharp box_11111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt125 pt123 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private def box_11111111111111110011111 : RayRectangle := box_1111111111111111001111.half true true

private def pw559 := cornerPower qLo qHi (1275061/1280000:ℚ) (9938911792929,9938911792933) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (1274939/1280000:ℚ) (9937404580239,9937404580242) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (1279939/1280000:ℚ) (9999244676835,9999244676838) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw510,pw510,![pw559,pw560,pw561,pw561]⟩

private def pw562 := cornerPower (2-qHi) (2-qLo) (2048/2039:ℚ) (10018295862768,10018295862772) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (2039/2048:ℚ) (255/256:ℚ) pw562.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((2039/2048:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw562 (B:=(2039/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110011111 : CornerCheck form profiles criticalQ box_11111111111111110011111 :=
  cornerCheck_sharp box_11111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt124 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap58Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private theorem check_1111111111111111001111 : CornerCheck form profiles criticalQ box_1111111111111111001111 :=
  cornerCheck_split box_1111111111111111001111 true check_11111111111111110011110 check_11111111111111110011111

private theorem check_111111111111111100111 : CornerCheck form profiles criticalQ box_111111111111111100111 :=
  cornerCheck_split box_111111111111111100111 false check_1111111111111111001110 check_1111111111111111001111

private theorem check_11111111111111110011 : CornerCheck form profiles criticalQ box_11111111111111110011 :=
  cornerCheck_split box_11111111111111110011 true check_111111111111111100110 check_111111111111111100111

private theorem check_1111111111111111001 : CornerCheck form profiles criticalQ box_1111111111111111001 :=
  cornerCheck_split box_1111111111111111001 false check_11111111111111110010 check_11111111111111110011

private theorem check_111111111111111100 : CornerCheck form profiles criticalQ box_111111111111111100 :=
  cornerCheck_split box_111111111111111100 true check_1111111111111111000 check_1111111111111111001

private def box_111111111111111101 : RayRectangle := box_11111111111111110.half false true

private def pw563 := cornerPower qLo qHi (510397983/512000000:ℚ) (9950452887560,9950452887563) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (511602017/512000000:ℚ) (9987682720573,9987682720576) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (513602017/512000000:ℚ) (10049637882272,10049637882275) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw107,pw510,![pw563,pw564,pw564,pw565]⟩

private def pw566 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap61Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw566.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw566 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw484.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw484 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111101 : CornerCheck form profiles criticalQ box_111111111111111101 :=
  cornerCheck_sharp box_111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt127 pt109 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_split box_11111111111111110 false check_111111111111111100 check_111111111111111101

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw567 := cornerPower qLo qHi (511626417/512000000:ℚ) (9988437721292,9988437721295) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (510373583/512000000:ℚ) (9949698947805,9949698947809) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (512373583/512000000:ℚ) (10011567214775,10011567214778) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw510,pw107,![pw567,pw568,pw569,pw568]⟩

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt110 pt127 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap62Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def box_11111111111111111100 : RayRectangle := box_1111111111111111110.half false false

private def box_111111111111111111000 : RayRectangle := box_11111111111111111100.half true false

private def box_1111111111111111110000 : RayRectangle := box_111111111111111111000.half false false

private def box_11111111111111111100000 : RayRectangle := box_1111111111111111110000.half true false

private def pw570 := cornerPower qLo qHi (2041/2048:ℚ) (9945880659490,9945880659493) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (4081797217/4096000000:ℚ) (9945097564458,9945097564461) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (4080202783/4096000000:ℚ) (9938941069363,9938941069367) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (4096202783/4096000000:ℚ) (10000784687754,10000784687757) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (4094202783/4096000000:ℚ) (9993046494215,9993046494218) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw510,pw570,![pw571,pw572,pw573,pw574]⟩

private def pw575 := cornerPower qLo qHi (1021/1024:ℚ) (9953605356567,9953605356570) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (2040471183/2048000000:ℚ) (9941796603146,9941796603149) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (2041528817/2048000000:ℚ) (9949965334868,9949965334872) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (2047528817/2048000000:ℚ) (9996353724945,9996353724948) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (2049528817/2048000000:ℚ) (10011834211974,10011834211977) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw575,pw510,![pw576,pw577,pw578,pw579]⟩

private def pw580 := cornerPower qLo qHi (4082544383/4096000000:ℚ) (9947983037130,9947983037133) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (4083455617/4096000000:ℚ) (9951502540445,9951502540448) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (4095455617/4096000000:ℚ) (9997893571531,9997893571534) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (4097455617/4096000000:ℚ) (10005633149778,10005633149781) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw575,pw570,![pw580,pw581,pw582,pw583]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1021/1024:ℚ) pw566.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1021/1024:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw566 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (2041/2048:ℚ) pw566.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((2041/2048:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw566 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100000 : CornerCheck form profiles criticalQ box_11111111111111111100000 :=
  cornerCheck_sharp box_11111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_11111111111111111100001 : RayRectangle := box_1111111111111111110000.half true true

private def pw584 := cornerPower qLo qHi (2041699617/2048000000:ℚ) (9951284756311,9951284756315) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (2040300383/2048000000:ℚ) (9940477646158,9940477646162) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (2048300383/2048000000:ℚ) (10002324786201,10002324786204) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (2046300383/2048000000:ℚ) (9986849730131,9986849730134) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw510,pw575,![pw584,pw585,pw586,pw587]⟩

private def pw588 := cornerPower qLo qHi (5105183/5120000:ℚ) (9954170891330,9954170891333) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (5104817/5120000:ℚ) (9953039833662,9953039833666) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (5119817/5120000:ℚ) (9999433505652,9999433505655) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw575,pw575,![pw588,pw589,pw590,pw590]⟩

private def pw591 := cornerPower (2-qHi) (2-qLo) (2048/2041:ℚ) (10014220252012,10014220252015) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (2041/2048:ℚ) (1021/1024:ℚ) pw591.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((2041/2048:ℚ):ℝ) ((1021/1024:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw591 (B:=(2041/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100001 : CornerCheck form profiles criticalQ box_11111111111111111100001 :=
  cornerCheck_sharp box_11111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt133 pt132 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap63Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_1111111111111111110000 : CornerCheck form profiles criticalQ box_1111111111111111110000 :=
  cornerCheck_split box_1111111111111111110000 true check_11111111111111111100000 check_11111111111111111100001

private def box_1111111111111111110001 : RayRectangle := box_111111111111111111000.half false true

private def pw592 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (1020422383/1024000000:ℚ) (9944681722339,9944681722342) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (1021577617/1024000000:ℚ) (9962531944423,9962531944426) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (1023577617/1024000000:ℚ) (9993463081590,9993463081593) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (1025577617/1024000000:ℚ) (10024429592541,10024429592545) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw592,pw510,![pw593,pw594,pw595,pw596]⟩

private def pw597 := cornerPower qLo qHi (2042446783/2048000000:ℚ) (9957057335224,9957057335227) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (2043553217/2048000000:ℚ) (9965607875618,9965607875622) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (2047553217/2048000000:ℚ) (9996542533612,9996542533615) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (2049553217/2048000000:ℚ) (10012023128499,10012023128502) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw592,pw575,![pw597,pw598,pw599,pw600]⟩

private def pw601 := cornerPower (2-qHi) (2-qLo) (1024/1021:ℚ) (10012184565234,10012184565237) (by decide +kernel)

private def gap66Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (511/512:ℚ) pw601.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw601 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110001 : CornerCheck form profiles criticalQ box_1111111111111111110001 :=
  cornerCheck_sharp box_1111111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap66Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private theorem check_111111111111111111000 : CornerCheck form profiles criticalQ box_111111111111111111000 :=
  cornerCheck_split box_111111111111111111000 false check_1111111111111111110000 check_1111111111111111110001

private def box_111111111111111111001 : RayRectangle := box_11111111111111111100.half true true

private def box_1111111111111111110010 : RayRectangle := box_111111111111111111001.half false false

private def pw602 := cornerPower qLo qHi (1021650817/1024000000:ℚ) (9963663400065,9963663400068) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (1020349183/1024000000:ℚ) (9943551062745,9943551062748) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (1024349183/1024000000:ℚ) (10005405245665,10005405245668) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (1022349183/1024000000:ℚ) (9974460458495,9974460458498) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw510,pw592,![pw602,pw603,pw604,pw605]⟩

private def pw606 := cornerPower qLo qHi (2043675217/2048000000:ℚ) (9966550859454,9966550859457) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (2042324783/2048000000:ℚ) (9956114683007,9956114683011) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (2048324783/2048000000:ℚ) (10002513636483,10002513636486) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (2046324783/2048000000:ℚ) (9987038472526,9987038472530) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw575,pw592,![pw606,pw607,pw608,pw609]⟩

private theorem check_1111111111111111110010 : CornerCheck form profiles criticalQ box_1111111111111111110010 :=
  cornerCheck_sharp box_1111111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt137 pt134 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap63Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel)

private def box_1111111111111111110011 : RayRectangle := box_111111111111111111001.half false true

private def box_11111111111111111100110 : RayRectangle := box_1111111111111111110011.half true false

private def pw610 := cornerPower qLo qHi (2043/2048:ℚ) (9961332266820,9961332266823) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (4085748417/4096000000:ℚ) (9960360165515,9960360165518) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (4084251583/4096000000:ℚ) (9954577214518,9954577214521) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (4096251583/4096000000:ℚ) (10000973527304,10000973527307) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (4094251583/4096000000:ℚ) (9993235279824,9993235279828) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw575,pw610,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (4086495583/4096000000:ℚ) (9963247271598,9963247271601) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (4087504417/4096000000:ℚ) (9967145972631,9967145972634) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (4095504417/4096000000:ℚ) (9998082390931,9998082390934) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (4097504417/4096000000:ℚ) (10005822023111,10005822023114) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw592,pw610,![pw615,pw616,pw617,pw618]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (2043/2048:ℚ) pw601.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((2043/2048:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw601 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100110 : CornerCheck form profiles criticalQ box_11111111111111111100110 :=
  cornerCheck_sharp box_11111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt139 pt136 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel)

private def box_11111111111111111100111 : RayRectangle := box_1111111111111111110011.half true true

private def box_111111111111111111001110 : RayRectangle := box_11111111111111111100111.half false false

private def pw619 := cornerPower qLo qHi (2043061/2048000:ℚ) (9961803679955,9961803679958) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (2042939/2048000:ℚ) (9960860861918,9960860861922) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (2047939/2048000:ℚ) (9999527920554,9999527920557) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw610,pw610,![pw619,pw620,pw621,pw621]⟩

private def pw622 := cornerPower qLo qHi (4087724017/4096000000:ℚ) (9967994704940,9967994704944) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (4086275983/4096000000:ℚ) (9962398688502,9962398688505) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (4096275983/4096000000:ℚ) (10001067947572,10001067947575) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (4094275983/4096000000:ℚ) (9993329673123,9993329673126) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw610,pw592,![pw622,pw623,pw624,pw625]⟩

private def pw626 := cornerPower (2-qHi) (2-qLo) (2048/2043:ℚ) (10010150288631,10010150288634) (by decide +kernel)

private def gap68Cap : ℚ := cornerBlendUpper qHi (2043/2048:ℚ) (511/512:ℚ) pw626.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((2043/2048:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw626 (B:=(2043/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111001110 : CornerCheck form profiles criticalQ box_111111111111111111001110 :=
  cornerCheck_sharp box_111111111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt138 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_111111111111111111001111 : RayRectangle := box_11111111111111111100111.half false true

private def box_1111111111111111110011110 : RayRectangle := box_111111111111111111001111.half true false

private def pw627 := cornerPower qLo qHi (4087/4096:ℚ) (9965196551747,9965196551750) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (8173846017/8192000000:ℚ) (9964899014999,9964899015003) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (8172153983/8192000000:ℚ) (9961629764258,9961629764261) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (8192153983/8192000000:ℚ) (10000297923122,10000297923125) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (8190153983/8192000000:ℚ) (9996428619537,9996428619540) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw610,pw627,![pw628,pw629,pw630,pw631]⟩

private def pw632 := cornerPower qLo qHi (8174593183/8192000000:ℚ) (9966342772167,9966342772170) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (8175406817/8192000000:ℚ) (9967915053989,9967915053993) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (8191406817/8192000000:ℚ) (9998852352416,9998852352419) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (8193406817/8192000000:ℚ) (10002722002176,10002722002179) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw592,pw627,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap69Cap : ℚ := cornerBlendUpper qHi (2043/2048:ℚ) (4087/4096:ℚ) pw626.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((2043/2048:ℚ):ℝ) ((4087/4096:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw626 (B:=(2043/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110011110 : CornerCheck form profiles criticalQ box_1111111111111111110011110 :=
  cornerCheck_sharp box_1111111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt143 pt140 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel)

private def box_1111111111111111110011111 : RayRectangle := box_111111111111111111001111.half true true

private def pw637 := cornerPower qLo qHi (2555061/2560000:ℚ) (9969438627618,9969438627621) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (2554939/2560000:ℚ) (9968684157249,9968684157252) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (2559939/2560000:ℚ) (9999622335785,9999622335788) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw592,pw592,![pw637,pw638,pw639,pw639]⟩

private def pw640 := cornerPower (2-qHi) (2-qLo) (4096/4087:ℚ) (10009133678623,10009133678627) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (4087/4096:ℚ) (511/512:ℚ) pw640.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((4087/4096:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw640 (B:=(4087/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110011111 : CornerCheck form profiles criticalQ box_1111111111111111110011111 :=
  cornerCheck_sharp box_1111111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt142 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap68Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private theorem check_111111111111111111001111 : CornerCheck form profiles criticalQ box_111111111111111111001111 :=
  cornerCheck_split box_111111111111111111001111 true check_1111111111111111110011110 check_1111111111111111110011111

private theorem check_11111111111111111100111 : CornerCheck form profiles criticalQ box_11111111111111111100111 :=
  cornerCheck_split box_11111111111111111100111 false check_111111111111111111001110 check_111111111111111111001111

private theorem check_1111111111111111110011 : CornerCheck form profiles criticalQ box_1111111111111111110011 :=
  cornerCheck_split box_1111111111111111110011 true check_11111111111111111100110 check_11111111111111111100111

private theorem check_111111111111111111001 : CornerCheck form profiles criticalQ box_111111111111111111001 :=
  cornerCheck_split box_111111111111111111001 false check_1111111111111111110010 check_1111111111111111110011

private theorem check_11111111111111111100 : CornerCheck form profiles criticalQ box_11111111111111111100 :=
  cornerCheck_split box_11111111111111111100 true check_111111111111111111000 check_111111111111111111001

private def box_11111111111111111101 : RayRectangle := box_1111111111111111110.half false true

private def pw641 := cornerPower qLo qHi (1022397983/1024000000:ℚ) (9975215090178,9975215090182) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (1023602017/1024000000:ℚ) (9993840659934,9993840659937) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (1025602017/1024000000:ℚ) (10024807602269,10024807602272) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw107,pw592,![pw641,pw642,pw642,pw643]⟩

private def pw644 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw644.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw566.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw566 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111101 : CornerCheck form profiles criticalQ box_11111111111111111101 :=
  cornerCheck_sharp box_11111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt145 pt128 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel)

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_split box_1111111111111111110 false check_11111111111111111100 check_11111111111111111101

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw645 := cornerPower qLo qHi (1023626417/1024000000:ℚ) (9994218243543,9994218243546) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (1022373583/1024000000:ℚ) (9974837771703,9974837771706) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (1024373583/1024000000:ℚ) (10005782990471,10005782990474) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw592,pw107,![pw645,pw646,pw647,pw646]⟩

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt129 pt145 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap72Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def box_1111111111111111111100 : RayRectangle := box_111111111111111111110.half false false

private def box_11111111111111111111000 : RayRectangle := box_1111111111111111111100.half true false

private def box_111111111111111111110000 : RayRectangle := box_11111111111111111111000.half false false

private def box_1111111111111111111100000 : RayRectangle := box_111111111111111111110000.half true false

private def pw648 := cornerPower qLo qHi (4089/4096:ℚ) (9972926780921,9972926780924) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (8177797217/8192000000:ℚ) (9972534837923,9972534837926) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (8176202783/8192000000:ℚ) (9969453282409,9969453282412) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (8192202783/8192000000:ℚ) (10000392341036,10000392341039) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (8190202783/8192000000:ℚ) (9996523023967,9996523023970) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw592,pw648,![pw649,pw650,pw651,pw652]⟩

private def pw653 := cornerPower qLo qHi (2045/2048:ℚ) (9976792725056,9976792725059) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (4088471183/4096000000:ℚ) (9970882627484,9970882627487) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (4089528817/4096000000:ℚ) (9974971089007,9974971089010) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (4095528817/4096000000:ℚ) (9998176801124,9998176801127) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (4097528817/4096000000:ℚ) (10005916460271,10005916460274) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw653,pw592,![pw654,pw655,pw656,pw657]⟩

private def pw658 := cornerPower qLo qHi (8178544383/8192000000:ℚ) (9973979003279,9973979003283) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (8179455617/8192000000:ℚ) (9975740393149,9975740393152) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (8191455617/8192000000:ℚ) (9998946765293,9998946765296) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (8193455617/8192000000:ℚ) (10002816428536,10002816428539) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw653,pw648,![pw658,pw659,pw660,pw661]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (2045/2048:ℚ) pw644.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((2045/2048:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap74Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (4089/4096:ℚ) pw644.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((4089/4096:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111111111100000 :=
  cornerCheck_sharp box_1111111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt148 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private def box_1111111111111111111100001 : RayRectangle := box_111111111111111111110000.half true true

private def pw662 := cornerPower qLo qHi (4089699617/4096000000:ℚ) (9975631403053,9975631403056) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (4088300383/4096000000:ℚ) (9970222429468,9970222429472) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (4096300383/4096000000:ℚ) (10001162368169,10001162368172) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (4094300383/4096000000:ℚ) (9993424066750,9993424066753) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw592,pw653,![pw662,pw663,pw664,pw665]⟩

private def pw666 := cornerPower qLo qHi (10225183/10240000:ℚ) (9977075733887,9977075733890) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (10224817/10240000:ℚ) (9976509719188,9976509719191) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (10239817/10240000:ℚ) (9999716751345,9999716751348) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw653,pw653,![pw666,pw667,pw668,pw668]⟩

private def pw669 := cornerPower (2-qHi) (2-qLo) (4096/4089:ℚ) (10007101514158,10007101514161) (by decide +kernel)

private def gap75Cap : ℚ := cornerBlendUpper qHi (4089/4096:ℚ) (2045/2048:ℚ) pw669.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((4089/4096:ℚ):ℝ) ((2045/2048:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw669 (B:=(4089/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111111111100001 :=
  cornerCheck_sharp box_1111111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt151 pt150 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap73Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private theorem check_111111111111111111110000 : CornerCheck form profiles criticalQ box_111111111111111111110000 :=
  cornerCheck_split box_111111111111111111110000 true check_1111111111111111111100000 check_1111111111111111111100001

private def box_111111111111111111110001 : RayRectangle := box_11111111111111111111000.half false true

private def pw670 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (2044422383/2048000000:ℚ) (9972326704534,9972326704537) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (2045577617/2048000000:ℚ) (9981259483535,9981259483538) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (2047577617/2048000000:ℚ) (9996731343594,9996731343597) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (2049577617/2048000000:ℚ) (10012212046341,10012212046344) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw670,pw592,![pw671,pw672,pw673,pw674]⟩

private def pw675 := cornerPower qLo qHi (4090446783/4096000000:ℚ) (9978520141893,9978520141896) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (4091553217/4096000000:ℚ) (9982798471617,9982798471620) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (4095553217/4096000000:ℚ) (9998271211647,9998271211650) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (4097553217/4096000000:ℚ) (10006010897760,10006010897763) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw670,pw653,![pw675,pw676,pw677,pw678]⟩

private def pw679 := cornerPower (2-qHi) (2-qLo) (2048/2045:ℚ) (10006085959283,10006085959287) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (2045/2048:ℚ) (1023/1024:ℚ) pw679.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((2045/2048:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw679 (B:=(2045/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110001 : CornerCheck form profiles criticalQ box_111111111111111111110001 :=
  cornerCheck_sharp box_111111111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt152 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap76Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel)

private theorem check_11111111111111111111000 : CornerCheck form profiles criticalQ box_11111111111111111111000 :=
  cornerCheck_split box_11111111111111111111000 false check_111111111111111111110000 check_111111111111111111110001

private def box_11111111111111111111001 : RayRectangle := box_1111111111111111111100.half true true

private def box_111111111111111111110010 : RayRectangle := box_11111111111111111111001.half false false

private def pw680 := cornerPower qLo qHi (2045650817/2048000000:ℚ) (9981825597673,9981825597676) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (2044349183/2048000000:ℚ) (9971760789286,9971760789290) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (2048349183/2048000000:ℚ) (10002702488081,10002702488084) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (2046349183/2048000000:ℚ) (9987227216238,9987227216241) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw592,pw670,![pw680,pw681,pw682,pw683]⟩

private def pw684 := cornerPower qLo qHi (4091675217/4096000000:ℚ) (9983270259421,9983270259424) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (4090324783/4096000000:ℚ) (9978048436952,9978048436955) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (4096324783/4096000000:ℚ) (10001256789095,10001256789098) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (4094324783/4096000000:ℚ) (9993518460707,9993518460710) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw653,pw670,![pw684,pw685,pw686,pw687]⟩

private theorem check_111111111111111111110010 : CornerCheck form profiles criticalQ box_111111111111111111110010 :=
  cornerCheck_sharp box_111111111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt155 pt152 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap73Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private def box_111111111111111111110011 : RayRectangle := box_11111111111111111111001.half false true

private def box_1111111111111111111100110 : RayRectangle := box_111111111111111111110011.half true false

private def pw688 := cornerPower qLo qHi (4091/4096:ℚ) (9980659222148,9980659222151) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (8181748417/8192000000:ℚ) (9980172819277,9980172819280) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (8180251583/8192000000:ℚ) (9977279067122,9977279067125) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (8192251583/8192000000:ℚ) (10000486759279,10000486759282) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (8190251583/8192000000:ℚ) (9996617428725,9996617428728) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw653,pw688,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (8182495583/8192000000:ℚ) (9981617392740,9981617392743) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (8183504417/8192000000:ℚ) (9983567998497,9983567998500) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (8191504417/8192000000:ℚ) (9999041178499,9999041178502) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (8193504417/8192000000:ℚ) (10002910855225,10002910855228) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw670,pw688,![pw693,pw694,pw695,pw696]⟩

private def gap77Cap : ℚ := cornerBlendUpper qHi (2045/2048:ℚ) (4091/4096:ℚ) pw679.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((2045/2048:ℚ):ℝ) ((4091/4096:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw679 (B:=(2045/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111111111100110 :=
  cornerCheck_sharp box_1111111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt157 pt154 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel)

private def box_1111111111111111111100111 : RayRectangle := box_111111111111111111110011.half true true

private def box_11111111111111111111001110 : RayRectangle := box_1111111111111111111100111.half false false

private def pw697 := cornerPower qLo qHi (4091061/4096000:ℚ) (9980895096363,9980895096366) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (4090939/4096000:ℚ) (9980423349990,9980423349993) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (4095939/4096000:ℚ) (9999763959248,9999763959251) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw688,pw688,![pw697,pw698,pw699,pw699]⟩

private def pw700 := cornerPower qLo qHi (8183724017/8192000000:ℚ) (9983992619229,9983992619233) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (8182275983/8192000000:ℚ) (9981192809294,9981192809297) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (8192275983/8192000000:ℚ) (10000533968524,10000533968527) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (8190275983/8192000000:ℚ) (9996664631228,9996664631231) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw688,pw670,![pw700,pw701,pw702,pw703]⟩

private def pw704 := cornerPower (2-qHi) (2-qLo) (4096/4091:ℚ) (10005070755705,10005070755708) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (4091/4096:ℚ) (1023/1024:ℚ) pw704.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((4091/4096:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw704 (B:=(4091/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111001110 : CornerCheck form profiles criticalQ box_11111111111111111111001110 :=
  cornerCheck_sharp box_11111111111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt156 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_11111111111111111111001111 : RayRectangle := box_1111111111111111111100111.half false true

private def box_111111111111111111110011110 : RayRectangle := box_11111111111111111111001111.half true false

private def pw705 := cornerPower qLo qHi (8183/8192:ℚ) (9982592678035,9982592678038) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (16365846017/16384000000:ℚ) (9982443813455,9982443813458) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (16364153983/16384000000:ℚ) (9980808076905,9980808076908) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (16384153983/16384000000:ℚ) (10000148961151,10000148961154) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (16382153983/16384000000:ℚ) (9998214250915,9998214250918) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw688,pw705,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower qLo qHi (16366593183/16384000000:ℚ) (9983166151193,9983166151196) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (16367406817/16384000000:ℚ) (9983952770147,9983952770150) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (16383406817/16384000000:ℚ) (9999426170131,9999426170134) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (16385406817/16384000000:ℚ) (10001360966910,10001360966913) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw670,pw705,![pw710,pw711,pw712,pw713]⟩

private def pw714 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap79Cap : ℚ := cornerBlendUpper qHi (4091/4096:ℚ) (8183/8192:ℚ) pw704.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((4091/4096:ℚ):ℝ) ((8183/8192:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw704 (B:=(4091/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110011110 : CornerCheck form profiles criticalQ box_111111111111111111110011110 :=
  cornerCheck_sharp box_111111111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt161 pt158 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private def box_111111111111111111110011111 : RayRectangle := box_11111111111111111111001111.half true true

private def pw715 := cornerPower qLo qHi (5115061/5120000:ℚ) (9984714998328,9984714998331) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (5114939/5120000:ℚ) (9984337547269,9984337547272) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (5119939/5120000:ℚ) (9999811167234,9999811167237) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw670,pw670,![pw715,pw716,pw717,pw717]⟩

private def pw718 := cornerPower (2-qHi) (2-qLo) (8192/8183:ℚ) (10004563285587,10004563285590) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (8183/8192:ℚ) (1023/1024:ℚ) pw718.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((8183/8192:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw718 (B:=(8183/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110011111 : CornerCheck form profiles criticalQ box_111111111111111111110011111 :=
  cornerCheck_sharp box_111111111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt160 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap78Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel)

private theorem check_11111111111111111111001111 : CornerCheck form profiles criticalQ box_11111111111111111111001111 :=
  cornerCheck_split box_11111111111111111111001111 true check_111111111111111111110011110 check_111111111111111111110011111

private theorem check_1111111111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111111111100111 :=
  cornerCheck_split box_1111111111111111111100111 false check_11111111111111111111001110 check_11111111111111111111001111

private theorem check_111111111111111111110011 : CornerCheck form profiles criticalQ box_111111111111111111110011 :=
  cornerCheck_split box_111111111111111111110011 true check_1111111111111111111100110 check_1111111111111111111100111

private theorem check_11111111111111111111001 : CornerCheck form profiles criticalQ box_11111111111111111111001 :=
  cornerCheck_split box_11111111111111111111001 false check_111111111111111111110010 check_111111111111111111110011

private theorem check_1111111111111111111100 : CornerCheck form profiles criticalQ box_1111111111111111111100 :=
  cornerCheck_split box_1111111111111111111100 true check_11111111111111111111000 check_11111111111111111111001

private def box_1111111111111111111101 : RayRectangle := box_111111111111111111110.half false true

private def pw719 := cornerPower qLo qHi (2046397983/2048000000:ℚ) (9987604707611,9987604707614) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (2047602017/2048000000:ℚ) (9996920154892,9996920154895) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (2049602017/2048000000:ℚ) (10012400965498,10012400965501) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw107,pw670,![pw719,pw720,pw720,pw721]⟩

private def pw722 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap81Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw722.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw722 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap82Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw644.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111101 : CornerCheck form profiles criticalQ box_1111111111111111111101 :=
  cornerCheck_sharp box_1111111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt163 pt146 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_split box_111111111111111111110 false check_1111111111111111111100 check_1111111111111111111101

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw723 := cornerPower qLo qHi (2047626417/2048000000:ℚ) (9997108967507,9997108967510) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (2046373583/2048000000:ℚ) (9987415961266,9987415961269) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (2048373583/2048000000:ℚ) (10002891340994,10002891340997) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw670,pw107,![pw723,pw724,pw725,pw724]⟩

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt147 pt163 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap82Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private theorem check_1111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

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
  cornerCheck_split box_111111111 false check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/20:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(38003/500000:ℚ), (45001417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45626417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45001417/100000000:ℚ), (48022983/100000000:ℚ)], ![(26439/400000:ℚ), (71626417/160000000:ℚ), (77797983/160000000:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (9/20:ℚ), (49/100:ℚ)]]

theorem verified (x y : ℝ) (hx : ((3/4:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((3/4:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_111111.horizontal.Contains x := hx
  have hY : box_111111.vertical.Contains y := hy
  have H := check_111111 x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox0010010Chart0R111111
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, (((3/4:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) → (((3/4:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/20:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(38003/500000:ℚ), (45001417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45626417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45001417/100000000:ℚ), (48022983/100000000:ℚ)], ![(26439/400000:ℚ), (71626417/160000000:ℚ), (77797983/160000000:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (9/20:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfThinBandBox0010010Chart0R111111.center x y,?_⟩
  intro j
  have H := HlawkaHalfThinBandBox0010010Chart0R111111.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

