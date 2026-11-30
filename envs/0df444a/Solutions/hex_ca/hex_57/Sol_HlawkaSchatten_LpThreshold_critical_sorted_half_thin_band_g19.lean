-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:07:38.279242+00:00
-- url     : https://prove2.me/submissions/9659b90a-c30d-47ce-8f46-cc0bc09866b1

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

namespace HlawkaHalfThinBandBox11001Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(967199/1000000:ℚ), (258257/1000000:ℚ), (-14091/62500:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)] ![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)] ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)] ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)] ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)] ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)] ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)] ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]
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

private def pw1 := cornerPower qLo qHi (14091/62500:ℚ) (943250857847,943250857865) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (139091/62500:ℚ) (35534164320540,35534164320847) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (238531/400000:ℚ) (4407089665938,4407089665966) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (161469/400000:ℚ) (2374493576447,2374493576473) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (638531/400000:ℚ) (20986535276071,20986535276179) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (258257/1000000:ℚ) (1169835049076,1169835049096) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1741743/1000000:ℚ) (24096319901860,24096319902006) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (1258257/2000000:ℚ) (4797438675242,4797438675269) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (741743/2000000:ℚ) (2076038193938,2076038193963) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2741743/2000000:ℚ) (16486736914492,16486736914550) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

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

private def pw18 := cornerPower qLo qHi (5512363/8000000:ℚ) (5541519470023,5541519470048) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (4487637/8000000:ℚ) (3999998900526,3999998900553) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (11512363/8000000:ℚ) (17805006470947,17805006471019) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw18,pw20]⟩

private def pw21 := cornerPower qLo qHi (76591/125000:ℚ) (4600736118004,4600736118031) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (48409/125000:ℚ) (2223417220684,2223417220710) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (5643567/8000000:ℚ) (5752023402772,5752023402797) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4356433/8000000:ℚ) (3816233731852,3816233731880) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2356433/8000000:ℚ) (1440942343782,1440942343804) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3643567/8000000:ℚ) (2874981759173,2874981759200) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/103:ℚ) (8207851519947,8207851519992) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw32 := cornerPower qLo qHi (3127053/4000000:ℚ) (6769058728794,6769058728815) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2872947/4000000:ℚ) (5918199107404,5918199107428) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (5127053/4000000:ℚ) (14820789703014,14820789703057) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw32,pw33,pw32,pw34]⟩

private def pw35 := cornerPower qLo qHi (1115593/1600000:ℚ) (5646409381093,5646409381118) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (884407/1600000:ℚ) (3907717626795,3907717626823) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (315593/1600000:ℚ) (763155665438,763155665455) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1515593/1600000:ℚ) (9176860215646,9176860215655) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (1579927/2000000:ℚ) (6881941471820,6881941471840) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1420073/2000000:ℚ) (5811462584075,5811462584099) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (579927/2000000:ℚ) (1405511310872,1405511310894) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw28,pw44,pw45] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw46 := cornerPower qLo qHi (638531/800000:ℚ) (6995511758722,6995511758742) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (561469/800000:ℚ) (5705444728461,5705444728486) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (161469/800000:ℚ) (791497858814,791497858831) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (238531/800000:ℚ) (1469029888645,1469029888667) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw46,pw47,pw48,pw49]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw28,pw51,pw52] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw53 := cornerPower qLo qHi (5774771/8000000:ℚ) (5965409813063,5965409813087) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (4225229/8000000:ℚ) (3635678033324,3635678033352) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (10225229/8000000:ℚ) (14754691963809,14754691963851) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw53,pw54,pw55,pw54]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw59] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw60 := cornerPower qLo qHi (5709169/8000000:ℚ) (5858358029538,5858358029562) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4290831/8000000:ℚ) (3725552177725,3725552177752) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (6290831/8000000:ℚ) (6832167321240,6832167321261) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (290831/8000000:ℚ) (52303030484,52303030489) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (201591/250000:ℚ) (7109766648846,7109766648865) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (173409/250000:ℚ) (5600149013869,5600149013894) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (48409/250000:ℚ) (741139073560,741139073576) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw64,pw65,pw65,pw66]⟩

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw30,pw44,pw67] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw68 := cornerPower qLo qHi (3258257/4000000:ℚ) (7224703243982,7224703244001) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2741743/4000000:ℚ) (5495578971513,5495578971538) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (4741743/4000000:ℚ) (13094649912570,13094649912597) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw68,pw69,pw70,pw69]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw42.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw30,pw72,pw73] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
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

private def pw74 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (6995849/8000000:ℚ) (8084936843763,8084936843778) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (7004151/8000000:ℚ) (8100148924197,8100148924211) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (8995849/8000000:ℚ) (12043626503885,12043626503903) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw75,pw76,pw75,pw77]⟩

private def pw78 := cornerPower qLo qHi (7061451/8000000:ℚ) (8205429405896,8205429405910) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6938549/8000000:ℚ) (7980231946741,7980231946756) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (3061451/8000000:ℚ) (2181789285226,2181789285251) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (5061451/8000000:ℚ) (4840450233650,4840450233677) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw74,![pw78,pw79,pw80,pw81]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw42.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (64/83:ℚ) (8977244369436,8977244369464) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw82,pw83,pw84] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw85 := cornerPower qLo qHi (967199/1000000:ℚ) (9485126945232,9485126945238) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1032801/1000000:ℚ) (10524848770394,10524848770400) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw85,pw86,pw85,pw85]⟩

private def pw87 := cornerPower qLo qHi (3901597/4000000:ℚ) (9612902492297,9612902492302) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (4098403/4000000:ℚ) (10392708718419,10392708718425) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (1901597/4000000:ℚ) (3077158171009,3077158171036) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw87,pw88,pw89,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw90.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw92,pw93,pw94] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw95 := cornerPower qLo qHi (6352509/8000000:ℚ) (6938640857085,6938640857105) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (5647491/8000000:ℚ) (5758363607060,5758363607084) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (352509/8000000:ℚ) (70944380182,70944380187) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4352509/8000000:ℚ) (3810786981460,3810786981487) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1773563/2000000:ℚ) (8265922067410,8265922067423) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1726437/2000000:ℚ) (7920521318863,7920521318878) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (273563/2000000:ℚ) (427204449340,427204449352) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (773563/2000000:ℚ) (2218955504603,2218955504629) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw74,![pw99,pw100,pw101,pw102]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw83,pw103,pw44] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw104 := cornerPower qLo qHi (12737819/16000000:ℚ) (6967054891309,6967054891329) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (11262181/16000000:ℚ) (5731881628297,5731881628321) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1262181/16000000:ℚ) (178561977068,178561977076) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (6737819/16000000:ℚ) (2539142451842,2539142451869) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (2844261/3200000:ℚ) (8296229854940,8296229854953) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2755739/3200000:ℚ) (7890728112190,7890728112206) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (44261/3200000:ℚ) (11307084478,11307084481) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (844261/3200000:ℚ) (1210109297734,1210109297754) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw27,pw74,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw113.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_sharp box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw83,pw114,pw57] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw115 := cornerPower qLo qHi (7127053/8000000:ℚ) (8326578561297,8326578561310) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (6872947/8000000:ℚ) (7860976364841,7860976364857) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (872947/8000000:ℚ) (298609921603,298609921613) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1127053/8000000:ℚ) (447678322884,447678322896) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw74,![pw115,pw116,pw117,pw118]⟩

private def gap13Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_sharp box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt10 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw83,pw120,pw121] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw122 := cornerPower qLo qHi (1567199/1600000:ℚ) (9677026626814,9677026626819) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1632801/1600000:ℚ) (10326870012018,10326870012024) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (367199/1600000:ℚ) (970203102491,970203102509) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw122,pw123,pw124,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw125,pw126,pw13] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw127 := cornerPower qLo qHi (15704791/16000000:ℚ) (9709147664205,9709147664210) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (16295209/16000000:ℚ) (10294008600911,10294008600916) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1704791/16000000:ℚ) (287544494538,287544494547) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw127,pw128,pw129,pw129]⟩

private def pw130 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw125,pw130,pw103] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw131 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1870381/2000000:ℚ) (8992443716515,8992443716525) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1879619/2000000:ℚ) (9062940791005,9062940791014) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (120381/2000000:ℚ) (116304781348,116304781355) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (370381/2000000:ℚ) (690562689357,690562689372) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (28475411/32000000:ℚ) (8311399095712,8311399095726) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (27524589/32000000:ℚ) (7875847053539,7875847053555) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1524589/32000000:ℚ) (80294170846,80294170852) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (6475411/32000000:ℚ) (794734444740,794734444756) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw112,pw74,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (29958897/32000000:ℚ) (9008070619698,9008070619708) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (30041103/32000000:ℚ) (9047278805239,9047278805248) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (41103/32000000:ℚ) (261478048,261478051) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (3958897/32000000:ℚ) (364356422388,364356422399) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw112,pw131,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw145 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw145.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw90.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw147 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_sharp box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw52,pw145,pw147] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def box_1101111010 : RayRectangle := box_110111101.half true false

private def pw148 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (14608577/16000000:ℚ) (8657148213651,8657148213663) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (14391423/16000000:ℚ) (8454072704086,8454072704098) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (391423/16000000:ℚ) (27917383170,27917383175) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2608577/16000000:ℚ) (564285861068,564285861082) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw112,pw148,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (5849991/6400000:ℚ) (8672557608276,8672557608288) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (5750009/6400000:ℚ) (8438807819769,8438807819782) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (550009/6400000:ℚ) (204517669438,204517669446) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (649991/6400000:ℚ) (266501788148,266501788157) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw148,![pw153,pw154,pw155,pw156]⟩

private def gap16Cap : ℚ := 4*(pw144.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw144 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw90.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw158 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_1101111010 : CornerCheck form profiles criticalQ box_1101111010 :=
  cornerCheck_sharp box_1101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt23 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw119,pw158,pw120] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1101111011 : RayRectangle := box_110111101.half true true

private def pw159 := cornerPower qLo qHi (14995849/16000000:ℚ) (9023707534432,9023707534441) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (15004151/16000000:ℚ) (9031626819644,9031626819654) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1004151/16000000:ℚ) (124270020057,124270020063) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (995849/16000000:ℚ) (122645532463,122645532470) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw131,![pw159,pw160,pw161,pw162]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw50.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw163 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw164 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_1101111011 : CornerCheck form profiles criticalQ box_1101111011 :=
  cornerCheck_sharp box_1101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw52,pw163,pw164] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_split box_110111101 true check_1101111010 check_1101111011

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw165 := cornerPower qLo qHi (31442383/32000000:ℚ) (9725222910502,9725222910507) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (32557617/32000000:ℚ) (10277592394981,10277592394985) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1442383/32000000:ℚ) (73541164799,73541164804) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw112,pw0,![pw165,pw166,pw167,pw167]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw83.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_sharp box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw125,pw158,pw168] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def pw169 := cornerPower qLo qHi (1967199/2000000:ℚ) (9741307969530,9741307969535) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2032801/2000000:ℚ) (10261185860851,10261185860856) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (32801/2000000:ℚ) (14812058781,14812058784) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw169,pw170,pw171,pw171]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_sharp box_110111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw125,pw172,pw113] (by decide +kernel) (gx:=gap16Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

private def pw173 := cornerPower qLo qHi (12803421/16000000:ℚ) (7024011413629,7024011413649) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (11196579/16000000:ℚ) (5679052962157,5679052962181) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (5196579/16000000:ℚ) (1682288335027,1682288335050) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (2803421/16000000:ℚ) (632534450344,632534450359) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (14286907/16000000:ℚ) (8356968147375,8356968147388) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (13713093/16000000:ℚ) (7831266117848,7831266117864) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3713093/16000000:ℚ) (987472255014,987472255032) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (286907/16000000:ℚ) (17062985794,17062985798) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw27,pw74,![pw177,pw178,pw179,pw180]⟩

private def gap20Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw182 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw183 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt23 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw181,pw182,pw183] (by decide +kernel) (gx:=gap20Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw184 := cornerPower qLo qHi (6418111/8000000:ℚ) (7052553810502,7052553810521) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (5581889/8000000:ℚ) (5652706384213,5652706384238) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (3581889/8000000:ℚ) (2798228479653,2798228479680) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (418111/8000000:ℚ) (92981727956,92981727962) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (3579927/4000000:ℚ) (8387398574193,8387398574206) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (3420073/4000000:ℚ) (7801597412380,7801597412396) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1420073/4000000:ℚ) (1937154194690,1937154194714) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (420073/4000000:ℚ) (281022681486,281022681495) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw17,pw74,![pw188,pw189,pw190,pw191]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw113.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw181,pw192,pw168] (by decide +kernel) (gx:=gap21Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw193 := cornerPower qLo qHi (1438531/1600000:ℚ) (8448381794764,8448381794777) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (1361469/1600000:ℚ) (7742384791405,7742384791421) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (961469/1600000:ℚ) (4460982815653,4460982815680) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (561469/1600000:ℚ) (1901814909485,1901814909510) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw12,pw74,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt13 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw181,pw30,pw197] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def box_1110100000 : RayRectangle := box_111010000.half true false

private def pw198 := cornerPower qLo qHi (28541013/32000000:ℚ) (8341768246810,8341768246823) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (27458987/32000000:ℚ) (7846116051230,7846116051246) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (5458987/32000000:ℚ) (606301580650,606301580664) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2541013/32000000:ℚ) (180432370440,180432370448) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw112,pw74,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (7320689/8000000:ℚ) (8687977114457,8687977114468) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (7179311/8000000:ℚ) (8423553119613,8423553119626) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1179311/8000000:ℚ) (481021494912,481021494924) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (320689/8000000:ℚ) (61065792518,61065792523) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw112,pw148,![pw202,pw203,pw204,pw205]⟩

private def gap22Cap : ℚ := 4*(pw144.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw144 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw206 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_1110100000 : CornerCheck form profiles criticalQ box_1110100000 :=
  cornerCheck_sharp box_1110100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt30 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw119,pw164,pw206] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1110100001 : RayRectangle := box_111010000.half true true

private def pw207 := cornerPower qLo qHi (30024499/32000000:ℚ) (9039354456171,9039354456180) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (29975501/32000000:ℚ) (9015984838756,9015984838765) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3975501/32000000:ℚ) (366781446464,366781446475) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (24499/32000000:ℚ) (115147436,115147439) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw112,pw131,![pw207,pw208,pw209,pw210]⟩

private theorem check_1110100001 : CornerCheck form profiles criticalQ box_1110100001 :=
  cornerCheck_sharp box_1110100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw52,pw206,pw158] (by decide +kernel) (gx:=gap22Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_111010000 : CornerCheck form profiles criticalQ box_111010000 :=
  cornerCheck_split box_111010000 true check_1110100000 check_1110100001

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw211 := cornerPower qLo qHi (300573/320000:ℚ) (9055011380376,9055011380385) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (299427/320000:ℚ) (9000352867117,9000352867126) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (59427/320000:ℚ) (693631865112,693631865128) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (19427/320000:ℚ) (117897883730,117897883736) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw27,pw131,![pw211,pw212,pw213,pw214]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw145.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010001 : CornerCheck form profiles criticalQ box_111010001 :=
  cornerCheck_sharp box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt35 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw146,pw130,pw163] (by decide +kernel) (gx:=gap23Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw215 := cornerPower qLo qHi (6301597/6400000:ℚ) (9757402837044,9757402837048) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (6498403/6400000:ℚ) (10244789002571,10244789002575) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (498403/6400000:ℚ) (174949070581,174949070589) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw112,pw0,![pw215,pw216,pw217,pw217]⟩

private def pw218 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_111010010 : CornerCheck form profiles criticalQ box_111010010 :=
  cornerCheck_sharp box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw125,pw113,pw172] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw219 := cornerPower qLo qHi (15770393/16000000:ℚ) (9773507508802,9773507508807) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (16229607/16000000:ℚ) (10228401824191,10228401824196) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (2229607/16000000:ℚ) (439991015853,439991015865) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw219,pw220,pw221,pw221]⟩

private def pw222 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_111010011 : CornerCheck form profiles criticalQ box_111010011 :=
  cornerCheck_sharp box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw168,pw114] (by decide +kernel) (gx:=gap23Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw223 := cornerPower qLo qHi (7901597/8000000:ℚ) (9805746248131,9805746248135) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (8098403/8000000:ℚ) (10195656523378,10195656523382) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2098403/8000000:ℚ) (1198996925091,1198996925111) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw223,pw224,pw225,pw225]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_sharp box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt44 pt37 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw197,pw147] (by decide +kernel) (gx:=gap21Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw226 := cornerPower qLo qHi (15061451/16000000:ℚ) (9086355218064,9086355218073) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (14938549/16000000:ℚ) (8969118969788,8969118969798) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (4938549/16000000:ℚ) (1551829375437,1551829375460) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (2938549/16000000:ℚ) (681534949329,681534949344) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw17,pw131,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (15127053/16000000:ℚ) (9149162724103,9149162724111) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (14872947/16000000:ℚ) (8906771486760,8906771486770) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (8872947/16000000:ℚ) (3927959766977,3927959767004) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (6872947/16000000:ℚ) (2620325454945,2620325454972) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw12,pw131,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw235 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_sharp box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt46 pt38 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw146,pw234,pw235] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def pw236 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (6172929/6400000:ℚ) (9443522322212,9443522322218) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (6227071/6400000:ℚ) (9575137916067,9575137916073) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1827071/6400000:ℚ) (1371221153500,1371221153521) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1427071/6400000:ℚ) (926884087443,926884087461) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw17,pw236,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (30995849/32000000:ℚ) (9507227995230,9507227995236) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (31004151/32000000:ℚ) (9511264320088,9511264320094) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (17004151/32000000:ℚ) (3670939118136,3670939118164) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (15004151/32000000:ℚ) (3010542273213,3010542273240) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw12,pw236,![pw241,pw242,pw243,pw244]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw83.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_sharp box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw91,pw29,pw126] (by decide +kernel) (gx:=gap4Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half true true

private def pw245 := cornerPower qLo qHi (3967199/4000000:ℚ) (9870341191900,9870341191904) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (4032801/4000000:ℚ) (10130282259537,10130282259541) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2032801/4000000:ℚ) (3420395286949,3420395286977) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw245,pw246,pw247,pw247]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw146.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw248 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_sharp box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt45 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw57,pw248] (by decide +kernel) (gx:=gap4Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw249 := cornerPower qLo qHi (7258257/8000000:ℚ) (8570836623645,8570836623657) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (6741743/8000000:ℚ) (7624459874872,7624459874889) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8741743/8000000:ℚ) (11508899858481,11508899858495) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw249,pw250,pw251,pw250]⟩

private def pw252 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw253 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt38 pt14 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw181,pw252,pw253] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw254 := cornerPower qLo qHi (15258257/16000000:ℚ) (9275256053030,9275256053038) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (14741743/16000000:ℚ) (8782558795827,8782558795838) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (16741743/16000000:ℚ) (10744671761376,10744671761384) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw131,![pw254,pw255,pw256,pw255]⟩

private def pw257 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_sharp box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt47 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw146,pw257,pw157] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw258 := cornerPower qLo qHi (3038531/3200000:ℚ) (9212129764515,9212129764523) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (2961469/3200000:ℚ) (8844584663761,8844584663771) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2561469/3200000:ℚ) (7027423704934,7027423704953) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2161469/3200000:ℚ) (5369339401820,5369339401845) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw74,pw131,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (31127053/32000000:ℚ) (9571091606885,9571091606891) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (30872947/32000000:ℚ) (9447548645192,9447548645198) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (24872947/32000000:ℚ) (6707629562188,6707629562209) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (22872947/32000000:ℚ) (5873112485385,5873112485409) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw74,pw236,![pw262,pw263,pw264,pw265]⟩

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_sharp box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw91,pw50,pw28] (by decide +kernel) (gx:=gap9Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw266 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (31061451/32000000:ℚ) (9539140076057,9539140076063) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (30938549/32000000:ℚ) (9479386725156,9479386725162) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (20938549/32000000:ℚ) (5105573413561,5105573413588) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (18938549/32000000:ℚ) (4354520599819,4354520599846) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw266,pw236,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (15901597/16000000:ℚ) (9902697329059,9902697329062) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16098403/16000000:ℚ) (10097653361868,10097653361872) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (10098403/16000000:ℚ) (4821896109906,4821896109933) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw266,pw0,![pw271,pw272,pw273,pw273]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw42.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw274 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw274,pw13] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw275 := cornerPower qLo qHi (7967199/8000000:ℚ) (9935092531709,9935092531712) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (8032801/8000000:ℚ) (10065063330763,10065063330767) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (6032801/8000000:ℚ) (6393366212618,6393366212641) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw74,pw0,![pw275,pw276,pw277,pw277]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw59.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw278 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw279 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_sharp box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw278,pw279] (by decide +kernel) (gx:=gap27Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw280 := cornerPower qLo qHi (31258257/32000000:ℚ) (9635112880532,9635112880538) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (30741743/32000000:ℚ) (9383991169580,9383991169587) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (32741743/32000000:ℚ) (10369868679808,10369868679814) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw236,![pw280,pw281,pw282,pw281]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt52 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw93,pw92,pw93] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw283 := cornerPower qLo qHi (6238531/6400000:ℚ) (9603082553186,9603082553191) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (6161469/6400000:ℚ) (9415750115022,9415750115029) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (5761469/6400000:ℚ) (8465480656085,8465480656097) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (5361469/6400000:ℚ) (7553051511636,7553051511653) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw131,pw236,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (15967199/16000000:ℚ) (9967526766455,9967526766458) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (16032801/16000000:ℚ) (10032512199136,10032512199140) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (14032801/16000000:ℚ) (8122613431387,8122613431401) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw131,pw0,![pw287,pw288,pw289,pw289]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw119,pw82] (by decide +kernel) (gx:=gap15Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw290 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (63127053/64000000:ℚ) (9784678417525,9784678417529) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (62872947/64000000:ℚ) (9722326034110,9722326034114) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (56872947/64000000:ℚ) (8293393088027,8293393088040) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (54872947/64000000:ℚ) (7835922440280,7835922440296) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw131,pw290,![pw291,pw292,pw293,pw294]⟩

private def pw295 := cornerPower qLo qHi (63258257/64000000:ℚ) (9816930737403,9816930737407) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (62741743/64000000:ℚ) (9690188895933,9690188895938) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (64741743/64000000:ℚ) (10184314628114,10184314628119) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw290,![pw295,pw296,pw297,pw296]⟩

private def pw298 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw146.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw91,pw125,pw91] (by decide +kernel) (gx:=gap19Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def pw299 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (126995849/128000000:ℚ) (9875946412380,9875946412384) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (127004151/128000000:ℚ) (9876969703542,9876969703546) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (113004151/128000000:ℚ) (8207839327267,8207839327280) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (111004151/128000000:ℚ) (7978792691217,7978792691232) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw131,pw299,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (127258257/128000000:ℚ) (9908309322833,9908309322837) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (126741743/128000000:ℚ) (9844644648929,9844644648933) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (128741743/128000000:ℚ) (10092002017009,10092002017012) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw299,![pw304,pw305,pw306,pw305]⟩

private def pw307 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw93.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap19Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw308 := cornerPower qLo qHi (127127053/128000000:ℚ) (9892122983055,9892122983058) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (126872947/128000000:ℚ) (9860802287625,9860802287629) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (120872947/128000000:ℚ) (9131976215254,9131976215263) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (118872947/128000000:ℚ) (8893649393020,8893649393030) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw236,pw299,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (31967199/32000000:ℚ) (9983758510455,9983758510458) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (32032801/32000000:ℚ) (10016251230939,10016251230943) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (30032801/32000000:ℚ) (9043316310360,9043316310369) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw236,pw0,![pw312,pw313,pw314,pw314]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw91.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt60 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw52,pw52] (by decide +kernel) (gx:=gap24Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw315 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (254995849/256000000:ℚ) (9937901765789,9937901765792) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (255004151/256000000:ℚ) (9938414588730,9938414588733) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (241004151/256000000:ℚ) (9087606358057,9087606358065) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (239004151/256000000:ℚ) (8968367623474,8968367623484) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw236,pw315,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (255258257/256000000:ℚ) (9954115697087,9954115697090) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (254741743/256000000:ℚ) (9922210105969,9922210105973) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (256741743/256000000:ℚ) (10045962137775,10045962137778) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw315,![pw320,pw321,pw322,pw321]⟩

private def pw323 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw91.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt64 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap25Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw324 := cornerPower qLo qHi (255127053/256000000:ℚ) (9946007512036,9946007512039) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (254872947/256000000:ℚ) (9930311127443,9930311127446) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (248872947/256000000:ℚ) (9562352610490,9562352610496) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (246872947/256000000:ℚ) (9440842358164,9440842358171) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw290,pw315,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (63967199/64000000:ℚ) (9991878037293,9991878037296) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (64032801/64000000:ℚ) (10008124398053,10008124398056) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (62032801/64000000:ℚ) (9517221023013,9517221023019) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw290,pw0,![pw328,pw329,pw330,pw330]⟩

private def pw331 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw331.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt66 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw91,pw91] (by decide +kernel) (gx:=gap28Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw332 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (510995849/512000000:ℚ) (9968933037379,9968933037382) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (511004151/512000000:ℚ) (9969189742830,9969189742833) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (497004151/512000000:ℚ) (9539776966617,9539776966623) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (495004151/512000000:ℚ) (9479003298270,9479003298276) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw290,pw332,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (511258257/512000000:ℚ) (9977048113332,9977048113335) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (510741743/512000000:ℚ) (9961077027091,9961077027095) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (512741743/512000000:ℚ) (10022971345376,10022971345379) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw332,![pw337,pw338,pw339,pw338]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw93.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw340 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw331.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt68 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw341 := cornerPower qLo qHi (511127053/512000000:ℚ) (9972990270721,9972990270724) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (510872947/512000000:ℚ) (9965133080263,9965133080267) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (504872947/512000000:ℚ) (9780272805563,9780272805568) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (502872947/512000000:ℚ) (9718936996292,9718936996297) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw299,pw332,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (127967199/128000000:ℚ) (9995938714195,9995938714198) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (128032801/128000000:ℚ) (10004061894640,10004061894643) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (126032801/128000000:ℚ) (9757508488776,9757508488781) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw299,pw0,![pw345,pw346,pw347,pw347]⟩

private def pw348 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw348.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw348 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt70 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw218,pw218] (by decide +kernel) (gx:=gap29Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw349 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1022995849/1024000000:ℚ) (9984462059128,9984462059132) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1023004151/1024000000:ℚ) (9984590485304,9984590485307) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1009004151/1024000000:ℚ) (9768888199893,9768888199897) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (1007004151/1024000000:ℚ) (9738215694425,9738215694430) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw299,pw349,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (1023258257/1024000000:ℚ) (9988521623595,9988521623598) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (1022741743/1024000000:ℚ) (9980531510652,9980531510655) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (1024741743/1024000000:ℚ) (10011483241079,10011483241082) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw349,![pw354,pw355,pw356,pw355]⟩

private def pw357 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw348.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw348 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt72 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap30Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw358 := cornerPower qLo qHi (1023127053/1024000000:ℚ) (9986491765230,9986491765233) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (1022872947/1024000000:ℚ) (9982560921839,9982560921842) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1016872947/1024000000:ℚ) (9889911187918,9889911187922) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (1014872947/1024000000:ℚ) (9859098845554,9859098845558) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw315,pw349,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (255967199/256000000:ℚ) (9997969280988,9997969280991) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (256032801/256000000:ℚ) (10002030871218,10002030871221) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (254032801/256000000:ℚ) (9878479628663,9878479628667) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw315,pw0,![pw362,pw363,pw364,pw364]⟩

private def pw365 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw365.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw365 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt74 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw218,pw218] (by decide +kernel) (gx:=gap31Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def pw366 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2046995849/2048000000:ℚ) (9992229914901,9992229914904) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (2047004151/2048000000:ℚ) (9992294146345,9992294146349) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (2033004151/2048000000:ℚ) (9884194798348,9884194798352) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (2031004151/2048000000:ℚ) (9868787481216,9868787481220) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw315,pw366,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (2047258257/2048000000:ℚ) (9994260203621,9994260203624) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (2046741743/2048000000:ℚ) (9990264005049,9990264005052) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (2048741743/2048000000:ℚ) (10005741012546,10005741012549) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw366,![pw371,pw372,pw373,pw372]⟩

private def pw374 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw365.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw365 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap32Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw375 := cornerPower qLo qHi (2047127053/2048000000:ℚ) (9993245040231,9993245040234) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (2046872947/2048000000:ℚ) (9991279056667,9991279056670) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (2040872947/2048000000:ℚ) (9944899372033,9944899372036) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (2038872947/2048000000:ℚ) (9929457181825,9929457181828) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw332,pw366,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (511967199/512000000:ℚ) (9998984621467,9998984621470) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (512032801/512000000:ℚ) (10001015416583,10001015416586) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (510032801/512000000:ℚ) (9939171270576,9939171270580) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw332,pw0,![pw379,pw380,pw381,pw381]⟩

private def pw382 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw382.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw382 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt78 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw218,pw218] (by decide +kernel) (gx:=gap34Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def pw383 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (4094995849/4096000000:ℚ) (9996114678812,9996114678815) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (4095004151/4096000000:ℚ) (9996146799123,9996146799126) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (4081004151/4096000000:ℚ) (9942035169052,9942035169055) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (4079004151/4096000000:ℚ) (9934313787988,9934313787991) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw332,pw383,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower qLo qHi (4095258257/4096000000:ℚ) (9997129949777,9997129949780) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (4094741743/4096000000:ℚ) (9995131565011,9995131565014) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (4096741743/4096000000:ℚ) (10002870354262,10002870354265) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw383,![pw388,pw389,pw390,pw389]⟩

private def pw391 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw382.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw382 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt80 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap35Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw392 := cornerPower qLo qHi (4095127053/4096000000:ℚ) (9996622309538,9996622309541) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (4094872947/4096000000:ℚ) (9995639177310,9995639177313) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (4088872947/4096000000:ℚ) (9972435640714,9972435640717) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (4086872947/4096000000:ℚ) (9964705552079,9964705552082) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw349,pw383,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (1023967199/1024000000:ℚ) (9999492305976,9999492305979) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (1024032801/1024000000:ℚ) (10000507703534,10000507703537) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1022032801/1024000000:ℚ) (9969568513055,9969568513058) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw349,pw0,![pw396,pw397,pw398,pw398]⟩

private def pw399 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw399.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw399 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt82 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw218,pw218] (by decide +kernel) (gx:=gap36Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half true false

private def pw400 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (8190995849/8192000000:ℚ) (9998057269750,9998057269753) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (8191004151/8192000000:ℚ) (9998073331052,9998073331055) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (8177004151/8192000000:ℚ) (9971002038850,9971002038854) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (8175004151/8192000000:ℚ) (9967136923108,9967136923112) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw349,pw400,![pw401,pw402,pw403,pw404]⟩

private def pw405 := cornerPower qLo qHi (8191258257/8192000000:ℚ) (9998564936881,9998564936884) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (8190741743/8192000000:ℚ) (9997565673133,9997565673136) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (8192741743/8192000000:ℚ) (10001435139127,10001435139130) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw400,![pw405,pw406,pw407,pw406]⟩

private def pw408 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw399.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw399 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap37Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half true true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half true false

private def pw409 := cornerPower qLo qHi (8191/8192:ℚ) (9998065300400,9998065300403) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (16382733441/16384000000:ℚ) (9998774778361,9998774778364) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (16383266559/16384000000:ℚ) (9999290489952,9999290489955) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (16353266559/16384000000:ℚ) (9970285266444,9970285266447) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (16351266559/16384000000:ℚ) (9968352690718,9968352690721) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw349,pw409,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (16383258257/16384000000:ℚ) (9999282458938,9999282458941) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (16382741743/16384000000:ℚ) (9998782809224,9998782809227) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (16384741743/16384000000:ℚ) (10000717560061,10000717560064) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw409,![pw414,pw415,pw416,pw415]⟩

private def pw417 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def pw418 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (8191/8192:ℚ) pw418.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((8191/8192:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw418 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt88 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw218,pw222,pw218] (by decide +kernel) (gx:=gap37Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_111111111111111111111111 : RayRectangle := box_11111111111111111111111.half true true

private def box_1111111111111111111111110 : RayRectangle := box_111111111111111111111111.half false false

private def pw419 := cornerPower qLo qHi (16382995849/16384000000:ℚ) (9999028617461,9999028617464) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (16383004151/16384000000:ℚ) (9999036648399,9999036648402) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (16369004151/16384000000:ℚ) (9985497134484,9985497134487) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (16367004151/16384000000:ℚ) (9983563470986,9983563470989) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw366,pw409,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (2047967199/2048000000:ℚ) (9999746151798,9999746151801) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (2048032801/2048000000:ℚ) (10000253850577,10000253850580) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (2046032801/2048000000:ℚ) (9984779977678,9984779977681) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw366,pw0,![pw423,pw424,pw425,pw425]⟩

private def pw426 := cornerPower (2-qHi) (2-qLo) (8192/8191:ℚ) (10000506681332,10000506681335) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (8191/8192:ℚ) (1:ℚ) pw426.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((8191/8192:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(8191/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt86 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw222,pw218,pw218] (by decide +kernel) (gx:=gap38Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111111111111111111111 : RayRectangle := box_111111111111111111111111.half false true

private theorem check_1111111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111111 :=
  cornerCheck_split box_111111111111111111111111 false check_1111111111111111111111110 check_1111111111111111111111111

private theorem check_11111111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111111 :=
  cornerCheck_split box_11111111111111111111111 true check_111111111111111111111110 check_111111111111111111111111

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
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox11001Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox101Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(812061/1000000:ℚ), (17541/25000:ℚ), (-513701/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (11/50:ℚ), (11/50:ℚ), (7/100:ℚ)] ![(28812061/100000000:ℚ), (717541/2500000:ℚ), (42486299/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)] ![(26812061/100000000:ℚ), (667541/2500000:ℚ), (46486299/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)] ![(23937061/100000000:ℚ), (104927/312500:ℚ), (42486299/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)] ![(19937061/100000000:ℚ), (104927/312500:ℚ), (46486299/100000000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (43/200:ℚ), (43/200:ℚ), (7/100:ℚ)] ![(57/200:ℚ), (57/200:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (47/200:ℚ), (47/200:ℚ), (3/100:ℚ)] ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)] ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)] ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)]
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

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (812061/1000000:ℚ) (7189544999189,7189544999208) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1187939/1000000:ℚ) (13138503705097,13138503705124) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1734543/4000000:ℚ) (2659848239869,2659848239896) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4265457/4000000:ℚ) (11072081984327,11072081984338) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (3734543/4000000:ℚ) (8968760214340,8968760214350) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (737471/1000000:ℚ) (6171357429967,6171357429990) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (762529/1000000:ℚ) (6506999210476,6506999210498) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1237471/1000000:ℚ) (14017305952165,14017305952200) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1436183/4000000:ℚ) (1972100754791,1972100754815) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2563817/4000000:ℚ) (4941150577907,4941150577934) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3436183/4000000:ℚ) (7859923147790,7859923147806) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_sharp box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (662881/1000000:ℚ) (5211732013517,5211732013543) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (337119/1000000:ℚ) (1784654401243,1784654401266) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1662881/1000000:ℚ) (22390133037601,22390133037726) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (1137823/4000000:ℚ) (1363432997728,1363432997749) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (862177/4000000:ℚ) (878375577718,878375577735) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (3137823/4000000:ℚ) (6806047064552,6806047064573) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (5137823/4000000:ℚ) (14870164452006,14870164452049) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/107:ℚ) (8079082658196,8079082658243) (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_sharp box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw31 := cornerPower qLo qHi (110421/2000000:ℚ) (101426522707,101426522713) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1889579/2000000:ℚ) (9139174968938,9139174968946) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2110421/2000000:ℚ) (10889090436333,10889090436342) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (38759/2000000:ℚ) (19297550826,19297550830) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1038759/2000000:ℚ) (3540414276771,3540414276799) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1961241/2000000:ℚ) (9694587905837,9694587905842) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (961241/2000000:ℚ) (3130895434246,3130895434274) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_sharp box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw39,pw40,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw41 := cornerPower qLo qHi (271733/1600000:ℚ) (602024795705,602024795720) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (928267/1600000:ℚ) (4219298573875,4219298573902) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1471733/1600000:ℚ) (8759517764319,8759517764330) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (1071733/1600000:ℚ) (5298630316301,5298630316326) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (152389/1600000:ℚ) (240707491440,240707491449) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (247611/1600000:ℚ) (519547860315,519547860328) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1352389/1600000:ℚ) (7660703410365,7660703410382) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1752389/1600000:ℚ) (11551083346746,11551083346760) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw50.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (64/83:ℚ) (8977244369436,8977244369464) (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_sharp box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw54] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw55 := cornerPower qLo qHi (212061/1600000:ℚ) (406390095734,406390095746) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (587939/1600000:ℚ) (2045868797105,2045868797130) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1412061/1600000:ℚ) (8203318881594,8203318881608) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw55,pw56,pw57,pw57]⟩

private def pw58 := cornerPower qLo qHi (113349/2000000:ℚ) (105722213495,105722213501) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (613349/2000000:ℚ) (1536042915543,1536042915566) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1886651/2000000:ℚ) (9116739503349,9116739503357) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1386651/2000000:ℚ) (5596176259754,5596176259778) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw58,pw59,pw60,pw61]⟩

private def gap3Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_sharp box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw63,pw64,pw65] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw66 := cornerPower qLo qHi (606909/16000000:ℚ) (55946636844,55946636849) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (5393091/16000000:ℚ) (1784228075747,1784228075771) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (14606909/16000000:ℚ) (8655581579921,8655581579933) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (12606909/16000000:ℚ) (6853909546792,6853909546813) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw49,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (10189/16000000:ℚ) (85995989,85995992) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1989811/16000000:ℚ) (367384240200,367384240211) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (14010189/16000000:ℚ) (8101878404058,8101878404073) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16010189/16000000:ℚ) (10010095119081,10010095119084) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw19,pw49,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw75.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_sharp box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw77,pw53,pw78] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def pw79 := cornerPower qLo qHi (187939/2000000:ℚ) (235625763154,235625763163) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1812061/2000000:ℚ) (8552103992504,8552103992516) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw79,pw79,pw80,pw80]⟩

private def gap5Cap : ℚ := 4*(pw74.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_sharp box_0011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt11 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw82,pw83,pw84] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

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

private def pw85 := cornerPower qLo qHi (513701/1000000:ℚ) (3479259724969,3479259724997) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2513701/1000000:ℚ) (43100476634613,43100476635039) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw85,pw85,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (541103/4000000:ℚ) (419774642150,419774642162) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (2541103/4000000:ℚ) (4871947489328,4871947489355) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (8541103/4000000:ℚ) (33279146901698,33279146901970) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw87,pw88,pw88,pw89]⟩

private def gap6Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (64/161:ℚ) (6818940904680,6818940904750) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw92,pw93] (by decide +kernel) (gx:=gap6Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw94 := cornerPower qLo qHi (839463/4000000:ℚ) (841982008335,841982008352) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2839463/4000000:ℚ) (5809247685077,5809247685101) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (6839463/4000000:ℚ) (23401088275807,23401088275943) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw94,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (6609/320000:ℚ) (21345957375,21345957379) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (86609/320000:ℚ) (1260073742563,1260073742584) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (246609/320000:ℚ) (6617221446865,6617221446886) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (486609/320000:ℚ) (19431707997608,19431707997698) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw97,pw98,pw99,pw100]⟩

private def gap7Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_sharp box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt9 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw102,pw29,pw103] (by decide +kernel) (gx:=gap7Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def pw104 := cornerPower qLo qHi (92717/1600000:ℚ) (109512530810,109512530817) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1292717/1600000:ℚ) (7131917073499,7131917073519) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2092717/1600000:ℚ) (15303529376568,15303529376615) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw104,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (262529/2000000:ℚ) (400217911503,400217911515) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (237471/2000000:ℚ) (341385389548,341385389559) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1737471/2000000:ℚ) (8000904531560,8000904531575) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (2237471/2000000:ℚ) (11946237169423,11946237169440) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw107,pw108,pw109,pw110]⟩

private def gap8Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_sharp box_011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt14 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw111,pw112,pw113] (by decide +kernel) (gx:=gap8Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011011 : RayRectangle := box_01101.half false true

private def pw114 := cornerPower qLo qHi (337119/2000000:ℚ) (594884800413,594884800427) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (662881/2000000:ℚ) (1737244004504,1737244004528) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1662881/2000000:ℚ) (7463377679237,7463377679255) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (2662881/2000000:ℚ) (15741471695036,15741471695087) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw114,pw115,pw116,pw117]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw50.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_sharp box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw82,pw118,pw119] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw120 := cornerPower qLo qHi (486299/2000000:ℚ) (1063242524515,1063242524534) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1513701/2000000:ℚ) (6430363874045,6430363874067) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (3513701/2000000:ℚ) (24428426344561,24428426344711) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw120,pw121,pw121,pw122]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (64/137:ℚ) (7291439200591,7291439200653) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt21 pt16 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw28,pw123,pw124] (by decide +kernel) (gx:=gap10Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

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

private def pw125 := cornerPower qLo qHi (1292859/4000000:ℚ) (1669405734098,1669405734121) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3292859/4000000:ℚ) (7346686372535,7346686372553) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (4707141/4000000:ℚ) (12943521118905,12943521118931) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw125,pw126,pw127,pw125]⟩

private def pw128 := cornerPower qLo qHi (1591219/4000000:ℚ) (2320020945907,2320020945933) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (4408781/4000000:ℚ) (11667510312495,11667510312510) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (408781/4000000:ℚ) (269144073781,269144073791) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw128,pw128,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt23 pt7 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw83,pw132,pw133] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw134 := cornerPower qLo qHi (1668737/8000000:ℚ) (833897574636,833897574653) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3668737/8000000:ℚ) (2906523546828,2906523546856) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (8331263/8000000:ℚ) (10664202869927,10664202869935) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (2331263/8000000:ℚ) (1416624067460,1416624067481) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (1967097/8000000:ℚ) (1082278603582,1082278603602) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (8032903/8000000:ℚ) (10065265898502,10065265898505) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (4032903/8000000:ℚ) (3376896121134,3376896121162) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw138,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw143 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_sharp box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt25 pt11 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw141,pw142,pw143] (by decide +kernel) (gx:=gap2Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw144 := cornerPower qLo qHi (2420493/16000000:ℚ) (501173566860,501173566873) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4420493/16000000:ℚ) (1301852697565,1301852697586) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (15579507/16000000:ℚ) (9586672530789,9586672530795) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (9579507/16000000:ℚ) (4435137500965,4435137500992) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw49,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (37661/500000:ℚ) (165944642582,165944642590) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (100161/500000:ℚ) (782106852443,782106852460) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (462339/500000:ℚ) (8832756487712,8832756487722) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (399839/500000:ℚ) (7016558502740,7016558502760) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw49,pw19,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (2718853/16000000:ℚ) (602559682742,602559682756) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (15281147/16000000:ℚ) (9297319646211,9297319646218) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (11281147/16000000:ℚ) (5747188387765,5747188387789) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw49,pw49,![pw152,pw152,pw153,pw154]⟩

private def gap11Cap : ℚ := 4*(pw74.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_sharp box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw155,pw64,pw15] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw156 := cornerPower qLo qHi (784801/6400000:ℚ) (359279801436,359279801447) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1184801/6400000:ℚ) (690176533499,690176533514) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (6015199/6400000:ℚ) (9063939551118,9063939551127) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (4815199/6400000:ℚ) (6370198206369,6370198206392) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw49,pw74,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (180829/1280000:ℚ) (449649358438,449649358450) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (100829/1280000:ℚ) (178154393600,178154393608) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1179171/1280000:ℚ) (8780570741149,8780570741160) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (1099171/1280000:ℚ) (7855306194346,7855306194361) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw74,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_sharp box_100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt14 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw165,pw83,pw112] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw166 := cornerPower qLo qHi (844473/6400000:ℚ) (403530317038,403530317050) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (5955527/6400000:ℚ) (8921839929851,8921839929861) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (5155527/6400000:ℚ) (7098409859240,7098409859259) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw166,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (2868033/16000000:ℚ) (655795889813,655795889828) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1868033/16000000:ℚ) (332391038758,332391038768) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (15131967/16000000:ℚ) (9153873825226,9153873825235) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (12131967/16000000:ℚ) (6449192179782,6449192179804) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw74,pw49,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw173.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw173.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_sharp box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt29 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw174,pw175,pw15] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw176 := cornerPower qLo qHi (3017213/16000000:ℚ) (710677325181,710677325196) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1017213/16000000:ℚ) (126841849985,126841849992) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (14982787/16000000:ℚ) (9011252872212,9011252872221) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (12982787/16000000:ℚ) (7180611045620,7180611045639) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw19,pw49,![pw176,pw177,pw178,pw179]⟩

private def gap15Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_sharp box_1001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw165,pw76,pw83,pw29] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw180 := cornerPower qLo qHi (2116277/8000000:ℚ) (1215224337453,1215224337473) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1116277/8000000:ℚ) (440913125249,440913125261) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (7883723/8000000:ℚ) (9770612943684,9770612943688) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (4883723/8000000:ℚ) (4573838017124,4573838017151) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw49,pw13,![pw180,pw181,pw182,pw183]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw75.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw184 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def pw185 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_sharp box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt26 pt29 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw184,pw102,pw84,pw185] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw186 := cornerPower qLo qHi (2190867/8000000:ℚ) (1283807312034,1283807312055) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (690867/8000000:ℚ) (206102120236,206102120244) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (7809133/8000000:ℚ) (9624501240105,9624501240111) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (5309133/8000000:ℚ) (5221213617181,5221213617207) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw74,pw13,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_sharp box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw62,pw190,pw28] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw191 := cornerPower qLo qHi (2265457/8000000:ℚ) (1353770037539,1353770037560) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (265457/8000000:ℚ) (45257297212,45257297216) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (7734543/8000000:ℚ) (9479203645919,9479203645926) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (5734543/8000000:ℚ) (5899679405043,5899679405067) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw191,pw192,pw193,pw194]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_sharp box_100101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw75,pw64,pw15] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

private def pw195 := cornerPower qLo qHi (1740399/4000000:ℚ) (2674095136680,2674095136707) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (740399/4000000:ℚ) (690026414079,690026414094) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (4259601/4000000:ℚ) (11047999054091,11047999054102) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1259601/4000000:ℚ) (1601854375107,1601854375130) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw200 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt24 pt26 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw199,pw78,pw200] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw201 := cornerPower qLo qHi (1889579/4000000:ℚ) (3046391656311,3046391656338) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (110421/4000000:ℚ) (33808840901,33808840906) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (4110421/4000000:ℚ) (10441052147522,10441052147528) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (2110421/4000000:ℚ) (3629696812111,3629696812139) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw201,pw202,pw203,pw204]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_sharp box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw50,pw39,pw185] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw205 := cornerPower qLo qHi (17541/25000:ℚ) (5702916322287,5702916322312) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (32459/25000:ℚ) (15126101992447,15126101992492) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw205,pw205,pw206,pw205]⟩

private def pw207 := cornerPower qLo qHi (77623/100000:ℚ) (6693279280010,6693279280031) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (27623/100000:ℚ) (1301473227681,1301473227702) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (122377/100000:ℚ) (13772123175676,13772123175709) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw207,pw208,pw209,pw208]⟩

private def pw210 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw211 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt40 pt24 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw211,pw113,pw143] (by decide +kernel) (gx:=gap0Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def pw212 := cornerPower qLo qHi (42541/50000:ℚ) (7740969743997,7740969744014) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (7459/50000:ℚ) (490187565875,490187565888) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (57459/50000:ℚ) (12465589152471,12465589152493) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw212,pw213,pw214,pw213]⟩

private def pw215 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_sharp box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw131,pw215,pw141] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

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

private def pw216 := cornerPower qLo qHi (112617/1000000:ℚ) (313926393881,313926393892) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (12383/1000000:ℚ) (9488564763,9488564767) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (887383/1000000:ℚ) (8274810300755,8274810300769) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1012383/1000000:ℚ) (10196975528949,10196975528954) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw49,pw19,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (1023489/6400000:ℚ) (547288640040,547288640054) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (176511/6400000:ℚ) (33759537007,33759537012) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (5776511/6400000:ℚ) (8500537624117,8500537624129) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (6176511/6400000:ℚ) (9452209145733,9452209145740) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw49,pw74,![pw220,pw221,pw222,pw223]⟩

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_sharp box_110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt31 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw81,pw53,pw84] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw224 := cornerPower qLo qHi (3315573/16000000:ℚ) (825241068291,825241068307) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (684427/16000000:ℚ) (67688464631,67688464637) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (14684427/16000000:ℚ) (8728499213972,8728499213983) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw49,pw49,![pw224,pw225,pw226,pw226]⟩

private def pw227 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw228 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_sharp box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt34 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw228,pw17,pw175] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw229 := cornerPower qLo qHi (3613933/16000000:ℚ) (946002993414,946002993432) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (2386067/16000000:ℚ) (489922960920,489922960933) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (14386067/16000000:ℚ) (8449086448668,8449086448680) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (16386067/16000000:ℚ) (10385128637008,10385128637014) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw49,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def pw234 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_sharp box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt20 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw233,pw111,pw53,pw234] (by decide +kernel) (gx:=gap16Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def pw235 := cornerPower qLo qHi (2414637/8000000:ℚ) (1497759432071,1497759432093) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (585363/8000000:ℚ) (158494430860,158494430868) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (7585363/8000000:ℚ) (9191063828028,9191063828036) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (6585363/8000000:ℚ) (7346058706154,7346058706173) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw49,pw13,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_sharp box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw239,pw175,pw53] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw240 := cornerPower qLo qHi (2563817/8000000:ℚ) (1647050192634,1647050192657) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1436183/8000000:ℚ) (657366918262,657366918277) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (7436183/8000000:ℚ) (8906220027490,8906220027500) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw240,pw241,pw242,pw242]⟩

private def pw243 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_sharp box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw174,pw83,pw244] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw245 := cornerPower qLo qHi (2862177/8000000:ℚ) (1961024604554,1961024604579) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (3137823/8000000:ℚ) (2268682354849,2268682354875) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (7137823/8000000:ℚ) (8346530410690,8346530410703) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (9137823/8000000:ℚ) (12346275114447,12346275114468) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_sharp box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt48 pt21 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw131,pw17,pw249] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw250 := cornerPower qLo qHi (1964169/4000000:ℚ) (3239179219499,3239179219527) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (535831/4000000:ℚ) (413310816806,413310816818) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4035831/4000000:ℚ) (10142348494863,10142348494867) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (2535831/4000000:ℚ) (4855936763009,4855936763036) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw49,pw3,![pw250,pw251,pw252,pw253]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_sharp box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt47 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw76,pw244,pw211] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw254 := cornerPower qLo qHi (2038759/4000000:ℚ) (3436298061772,3436298061800) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (961241/4000000:ℚ) (1043631811414,1043631811433) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (3961241/4000000:ℚ) (9846856934962,9846856934966) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (2961241/4000000:ℚ) (6209057910057,6209057910080) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw254,pw255,pw256,pw257]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_sharp box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw200,pw50,pw84,pw17] (by decide +kernel) (gx:=gap16Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw258 := cornerPower qLo qHi (2187939/4000000:ℚ) (3843266910588,3843266910616) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (1812061/4000000:ℚ) (2850701330833,2850701330860) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3812061/4000000:ℚ) (9265610640273,9265610640280) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw258,pw259,pw260,pw260]⟩

private def pw261 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw262 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw263 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_sharp box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt49 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw262,pw190,pw263] (by decide +kernel) (gx:=gap9Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw264 := cornerPower qLo qHi (3458897/8000000:ℚ) (2647476836816,2647476836843) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (6541103/8000000:ℚ) (7267958942090,7267958942108) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (12541103/8000000:ℚ) (20391876327934,20391876328035) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw264,pw265,pw265,pw266]⟩

private def pw267 := cornerPower (2-qHi) (2-qLo) (64/113:ℚ) (7898195449759,7898195449810) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt49 pt22 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw211,pw112,pw267] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw268 := cornerPower qLo qHi (2486299/4000000:ℚ) (4706463833589,4706463833616) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (3513701/4000000:ℚ) (8142808781565,8142808781580) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (5513701/4000000:ℚ) (16630954554186,16630954554246) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw268,pw269,pw269,pw270]⟩

private def pw271 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw272 := cornerPower (2-qHi) (2-qLo) (64/101:ℚ) (8274921621694,8274921621737) (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_sharp box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw271,pw65,pw83,pw272] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw273 := cornerPower qLo qHi (347787/400000:ℚ) (8011592338406,8011592338421) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (102213/400000:ℚ) (1150335065198,1150335065217) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (452213/400000:ℚ) (12146513548957,12146513548976) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw49,pw0,![pw273,pw274,pw275,pw274]⟩

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_sharp box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt50 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw184,pw263,pw91] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw276 := cornerPower qLo qHi (177623/200000:ℚ) (8285631658903,8285631658917) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (72377/200000:ℚ) (1996875212103,1996875212127) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (222377/200000:ℚ) (11830501880587,11830501880604) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw276,pw277,pw278,pw277]⟩

private def pw279 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt55 pt51 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw77,pw279,pw27] (by decide +kernel) (gx:=gap16Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw280 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (5591219/8000000:ℚ) (5667689015161,5667689015185) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2408781/8000000:ℚ) (1492006331030,1492006331052) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (8408781/8000000:ℚ) (10821897850096,10821897850105) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (4408781/8000000:ℚ) (3889170104167,3889170104194) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw280,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (5889579/8000000:ℚ) (6154473371730,6154473371754) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (4110421/8000000:ℚ) (3480350715840,3480350715867) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (8110421/8000000:ℚ) (10219647914165,10219647914170) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (6110421/8000000:ℚ) (6524233644146,6524233644167) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw280,![pw285,pw286,pw287,pw288]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt57 pt52 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw200,pw40,pw83] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw289 := cornerPower qLo qHi (92541/100000:ℚ) (8843841504041,8843841504051) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (57459/100000:ℚ) (4155196384161,4155196384188) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (107459/100000:ℚ) (11207755757456,11207755757467) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw289,pw290,pw291,pw290]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw292 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw292,pw234,pw28] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw293 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (10265457/16000000:ℚ) (4948933770821,4948933770847) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (7734543/16000000:ℚ) (3159734548638,3159734548665) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (15734543/16000000:ℚ) (9738316870467,9738316870472) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (13734543/16000000:ℚ) (7850690242197,7850690242213) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw293,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (2337119/4000000:ℚ) (4266804796800,4266804796827) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (2662881/4000000:ℚ) (5247157231692,5247157231718) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3662881/4000000:ℚ) (8697521293331,8697521293342) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (4662881/4000000:ℚ) (12751155232456,12751155232480) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw280,pw3,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (10862177/16000000:ℚ) (5412580673109,5412580673135) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (11137823/16000000:ℚ) (5631890745297,5631890745322) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15137823/16000000:ℚ) (9159489200016,9159489200024) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (17137823/16000000:ℚ) (11150347923466,11150347923477) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw280,pw293,![pw302,pw303,pw304,pw305]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw306 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw307 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_sharp box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw306,pw143,pw64,pw307] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw308 := cornerPower qLo qHi (6187939/8000000:ℚ) (6655903261605,6655903261626) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (5812061/8000000:ℚ) (6026579411172,6026579411196) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (7812061/8000000:ℚ) (9630221464936,9630221464941) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw280,pw280,![pw308,pw309,pw310,pw310]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw271.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw311 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_sharp box_1111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt58 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw311,pw84,pw39] (by decide +kernel) (gx:=gap17Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw312 := cornerPower qLo qHi (6486299/8000000:ℚ) (7171681192541,7171681192560) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (7513701/8000000:ℚ) (9053819611447,9053819611456) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (9513701/8000000:ℚ) (13160836777702,13160836777730) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw280,![pw312,pw313,pw313,pw314]⟩

private def pw315 := cornerPower (2-qHi) (2-qLo) (64/89:ℚ) (8720923285107,8720923285141) (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_sharp box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt54 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw83,pw64,pw315] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw316 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (13292859/16000000:ℚ) (7454319571017,7454319571035) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (8707141/16000000:ℚ) (3812260124647,3812260124674) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (16707141/16000000:ℚ) (10709495474998,10709495475006) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (10707141/16000000:ℚ) (5290648407221,5290648407247) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw316,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (13889579/16000000:ℚ) (7991610824934,7991610824949) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (12110421/16000000:ℚ) (6431048137788,6431048137811) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (16110421/16000000:ℚ) (10109603795403,10109603795406) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (14110421/16000000:ℚ) (8193939050572,8193939050586) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw280,pw316,![pw321,pw322,pw323,pw324]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw27.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt65 pt63 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw28,pw142,pw64] (by decide +kernel) (gx:=gap17Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw325 := cornerPower qLo qHi (192541/200000:ℚ) (9415369850277,9415369850284) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (157459/200000:ℚ) (6845131909727,6845131909748) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (207459/200000:ℚ) (10597526826476,10597526826483) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw280,pw0,![pw325,pw326,pw327,pw326]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw118.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt59 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw92,pw39,pw65] (by decide +kernel) (gx:=gap17Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def pw328 := cornerPower qLo qHi (6337119/8000000:ℚ) (6912016521120,6912016521140) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (6662881/8000000:ℚ) (7483585228749,7483585228767) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (7662881/8000000:ℚ) (9340379469945,9340379469952) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (8662881/8000000:ℚ) (11344775255705,11344775255718) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw316,pw280,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (14187939/16000000:ℚ) (8265400371922,8265400371935) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (13812061/16000000:ℚ) (7921034872348,7921034872364) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (15812061/16000000:ℚ) (9814467980153,9814467980157) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw316,pw316,![pw332,pw333,pw334,pw334]⟩

private def pw335 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_sharp box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt66 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw118,pw84,pw335] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw336 := cornerPower qLo qHi (14486299/16000000:ℚ) (8542578851150,8542578851162) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (15513701/16000000:ℚ) (9522572019975,9522572019981) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (17513701/16000000:ℚ) (11540440228553,11540440228567) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw316,![pw336,pw337,pw337,pw338]⟩

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_sharp box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt64 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw64,pw190,pw16] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def pw339 := cornerPower qLo qHi (392541/400000:ℚ) (9706060278759,9706060278764) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (357459/400000:ℚ) (8367588784859,8367588784872) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (407459/400000:ℚ) (10297163725749,10297163725754) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw316,pw0,![pw339,pw340,pw341,pw340]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw112,pw142,pw190] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw342 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (29889579/32000000:ℚ) (8975058236176,8975058236185) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (28110421/32000000:ℚ) (8143182059792,8143182059806) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (32110421/32000000:ℚ) (10054746778899,10054746778903) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (30110421/32000000:ℚ) (9080388869248,9080388869256) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw316,pw342,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (30486299/32000000:ℚ) (9260704586222,9260704586229) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (31513701/32000000:ℚ) (9760208579859,9760208579864) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (33513701/32000000:ℚ) (10760043347073,10760043347081) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw342,![pw347,pw348,pw348,pw349]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw118.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw190,pw84,pw78] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw350 := cornerPower qLo qHi (30187939/32000000:ℚ) (9117468546604,9117468546612) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (29812061/32000000:ℚ) (8938193650847,8938193650856) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (31812061/32000000:ℚ) (9907073697515,9907073697518) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw342,pw342,![pw350,pw351,pw352,pw352]⟩

private def pw353 := cornerPower qLo qHi (792541/800000:ℚ) (9852625574087,9852625574091) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (757459/800000:ℚ) (9170383158771,9170383158779) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (807459/800000:ℚ) (10148180416748,10148180416752) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw342,pw0,![pw353,pw354,pw355,pw354]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw17.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt71 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw190,pw83,pw244,pw190] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def pw356 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (61889579/64000000:ℚ) (9482417434574,9482417434580) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (60110421/64000000:ℚ) (9054013699676,9054013699685) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (64110421/64000000:ℚ) (10027359599909,10027359599912) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (62110421/64000000:ℚ) (9536102687557,9536102687563) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw342,pw356,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (62486299/64000000:ℚ) (9627733120439,9627733120444) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (63513701/64000000:ℚ) (9879835792638,9879835792642) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (65513701/64000000:ℚ) (10377453436580,10377453436585) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw356,![pw361,pw362,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw17.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw190,pw84,pw40] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw365 := cornerPower qLo qHi (62187939/64000000:ℚ) (9554973320785,9554973320791) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (61812061/64000000:ℚ) (9463599847407,9463599847413) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (63812061/64000000:ℚ) (9953496824694,9953496824697) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw356,pw356,![pw365,pw366,pw367,pw367]⟩

private def pw368 := cornerPower qLo qHi (1592541/1600000:ℚ) (9926211842929,9926211842933) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (1557459/1600000:ℚ) (9581877479147,9581877479153) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1607459/1600000:ℚ) (10073989654134,10073989654137) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw356,pw0,![pw368,pw369,pw370,pw369]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw175.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt75 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw190,pw64,pw84,pw190] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw371 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (125889579/128000000:ℚ) (9739939786585,9739939786590) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (124110421/128000000:ℚ) (9522670888768,9522670888774) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (128110421/128000000:ℚ) (10013676351336,10013676351339) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (126110421/128000000:ℚ) (9767034831362,9767034831367) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw356,pw371,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (126486299/128000000:ℚ) (9813215044936,9813215044940) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (127513701/128000000:ℚ) (9939850878505,9939850878509) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (129513701/128000000:ℚ) (10188081567687,10188081567692) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw371,![pw376,pw377,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw175.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt77 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw190,pw190,pw84,pw244] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw380 := cornerPower qLo qHi (126187939/128000000:ℚ) (9776552079159,9776552079163) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (125812061/128000000:ℚ) (9730435712523,9730435712528) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (127812061/128000000:ℚ) (9976738412443,9976738412446) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw371,pw371,![pw380,pw381,pw382,pw382]⟩

private def pw383 := cornerPower qLo qHi (3192541/3200000:ℚ) (9963080709944,9963080709947) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (3157459/3200000:ℚ) (9790114888677,9790114888681) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3207459/3200000:ℚ) (10036969664280,10036969664283) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw371,pw0,![pw383,pw384,pw385,pw384]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw64.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt79 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw190,pw190,pw84,pw190] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_11111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (11/50:ℚ), (11/50:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (43/200:ℚ), (43/200:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (47/200:ℚ), (47/200:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(28812061/100000000:ℚ), (717541/2500000:ℚ), (42486299/100000000:ℚ)], ![(26812061/100000000:ℚ), (667541/2500000:ℚ), (46486299/100000000:ℚ)], ![(23937061/100000000:ℚ), (104927/312500:ℚ), (42486299/100000000:ℚ)], ![(19937061/100000000:ℚ), (104927/312500:ℚ), (46486299/100000000:ℚ)], ![(57/200:ℚ), (57/200:ℚ), (43/100:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ)], ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)], ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)]]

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

end HlawkaHalfThinBandBox101Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 9 → Fin 4 → ℚ := ![![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)]]
      let A : Fin 9 → Fin 3 → ℚ := ![![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)], ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)], ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)], ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)], ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 9,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (11/50:ℚ), (11/50:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (43/200:ℚ), (43/200:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (47/200:ℚ), (47/200:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(28812061/100000000:ℚ), (717541/2500000:ℚ), (42486299/100000000:ℚ)], ![(26812061/100000000:ℚ), (667541/2500000:ℚ), (46486299/100000000:ℚ)], ![(23937061/100000000:ℚ), (104927/312500:ℚ), (42486299/100000000:ℚ)], ![(19937061/100000000:ℚ), (104927/312500:ℚ), (46486299/100000000:ℚ)], ![(57/200:ℚ), (57/200:ℚ), (43/100:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ)], ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)], ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox11001Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox11001Chart2.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 0 HlawkaHalfThinBandBox101Chart0.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox101Chart0.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

