-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_010_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:23.744463+00:00
-- url     : https://prove2.me/submissions/ebbb3a4f-0402-460c-b89d-cd724745c507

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

namespace HlawkaCompactBox010Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(636807/1048576:ℚ), (50787/262144:ℚ), (547749/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)] ![(283191787/1000000000:ℚ), (90409671/250000000:ℚ), (355169529/1000000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)] ![(70538159/250000000:ℚ), (70261097/200000000:ℚ), (366541879/1000000000:ℚ)],
  cornerProfileOf 0 ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(7963023/31250000:ℚ), (68750313/200000000:ℚ), (401431699/1000000000:ℚ)],
  cornerProfileOf 0 ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(8468199/25000000:ℚ), (331186827/1000000000:ℚ), (330085213/1000000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)] ![(333703469/1000000000:ℚ), (66651893/200000000:ℚ), (166518533/500000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)] ![(9970243/31250000:ℚ), (159139833/500000000:ℚ), (181336279/500000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(269297201/1000000000:ℚ), (318309173/1000000000:ℚ), (206196813/500000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)] ![(8636927/40000000:ℚ), (391278767/1000000000:ℚ), (196399029/500000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)] ![(13486489/62500000:ℚ), (186153871/500000000:ℚ), (205954217/500000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (5381191/8388608:ℚ) (4947673285593,4947673285619) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (11396025/8388608:ℚ) (16251769222950,16251769223006) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (7115827/16777216:ℚ) (2568089540699,2568089540726) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (18049997/16777216:ℚ) (11228817711329,11228817711341) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (15504435/16777216:ℚ) (8824557191549,8824557191560) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3690335/8388608:ℚ) (2721223180693,2721223180720) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (8892577/8388608:ℚ) (10968806076711,10968806076721) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (7884639/8388608:ℚ) (9064663610123,9064663610132) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (3734115/16777216:ℚ) (924189268431,924189268449) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (13043101/16777216:ℚ) (6709678697526,6709678697547) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (12122723/16777216:ℚ) (5974898678528,5974898678551) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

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

private def pw16 := cornerPower qLo qHi (1999479/8388608:ℚ) (1030215463744,1030215463762) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (6389129/8388608:ℚ) (6495027114182,6495027114204) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (10388087/8388608:ℚ) (14033206561200,14033206561235) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (352403/16777216:ℚ) (21925001805,21925001809) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (8036205/16777216:ℚ) (3114130429296,3114130429323) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (8741011/16777216:ℚ) (3557990834549,3557990834577) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (17129619/16777216:ℚ) (10334958482530,10334958482535) (by decide +kernel)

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

private def pw23 := cornerPower qLo qHi (10585099/33554432:ℚ) (1606373998819,1606373998842) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (31357941/33554432:ℚ) (8982523728958,8982523728967) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (35750923/33554432:ℚ) (11057213471529,11057213471540) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (3821675/33554432:ℚ) (319590600760,319590600771) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (21344149/33554432:ℚ) (4882033521131,4882033521157) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (28987499/33554432:ℚ) (7930358818818,7930358818834) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (20598891/33554432:ℚ) (4614629666891,4614629666918) (by decide +kernel)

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

private def pw32 := cornerPower qLo qHi (433659/2097152:ℚ) (822474456209,822474456225) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (1663493/2097152:ℚ) (6926895194756,6926895194776) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (2530811/2097152:ℚ) (13470390287570,13470390287600) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (10945/2097152:ℚ) (2412454727,2412454730) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1037631/2097152:ℚ) (3278355987137,3278355987165) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (2108097/2097152:ℚ) (10082845094330,10082845094334) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1059521/2097152:ℚ) (3388647392447,3388647392474) (by decide +kernel)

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

private def box_001100 : RayRectangle := box_00110.half false false

private def pw39 := cornerPower qLo qHi (2043259/16777216:ℚ) (355398733411,355398733422) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (10539653/16777216:ℚ) (4786369709926,4786369709953) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (10431867/16777216:ℚ) (4709020042421,4709020042448) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14626171/16777216:ℚ) (8045504357346,8045504357361) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (439963/33554432:ℚ) (10388948973,10388948976) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (16337253/33554432:ℚ) (3195853868732,3195853868760) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (25605787/33554432:ℚ) (6514885065645,6514885065667) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw45]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw46 := cornerPower qLo qHi (2941749/33554432:ℚ) (211089175189,211089175198) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (11330357/33554432:ℚ) (1789287794236,1789287794259) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (22224075/33554432:ℚ) (5204855614324,5204855614350) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (30612683/33554432:ℚ) (8646525489565,8646525489577) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw46,pw47,pw48,pw49]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw50 := cornerPower qLo qHi (50103/524288:ℚ) (241993628808,241993628817) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (181175/524288:ℚ) (1856028938827,1856028938851) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (474185/524288:ℚ) (8528263255722,8528263255734) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (343113/524288:ℚ) (5106890015404,5106890015430) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw50,pw51,pw52,pw53]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt9 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw54 := cornerPower qLo qHi (2766629/67108864:ℚ) (63840756516,63840756521) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (27932453/67108864:ℚ) (2492591100594,2492591100620) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (55953627/67108864:ℚ) (7496604600859,7496604600877) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (47565019/67108864:ℚ) (5795093517475,5795093517499) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (9530053/67108864:ℚ) (453368917426,453368917438) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (17918661/67108864:ℚ) (1233288509993,1233288510013) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (49190203/67108864:ℚ) (6112044983244,6112044983267) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (57578811/67108864:ℚ) (7844634987896,7844634987911) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw63.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw64 := cornerPower qLo qHi (6148341/67108864:ℚ) (226346690441,226346690449) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (22925557/67108864:ℚ) (1822545611620,1822545611644) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (52571915/67108864:ℚ) (6791295424751,6791295424772) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw64,pw65,pw66,pw66]⟩

private def pw67 := cornerPower qLo qHi (612181/4194304:ℚ) (473499962540,473499962553) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (1136469/4194304:ℚ) (1262304420964,1262304420984) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3582123/4194304:ℚ) (7787522311895,7787522311911) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (3057835/4194304:ℚ) (6059969840672,6059969840696) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw67,pw68,pw69,pw70]⟩

private def gap5Cap : ℚ := pw62.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw71 := cornerPower qLo qHi (15943237/134217728:ℚ) (341617245714,341617245725) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (41109061/134217728:ℚ) (1532962859933,1532962859955) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (109885883/134217728:ℚ) (7283120714829,7283120714847) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (101497275/134217728:ℚ) (6421789748308,6421789748330) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw30,pw62,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (22706661/134217728:ℚ) (598347133619,598347133633) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31095269/134217728:ℚ) (984839924648,984839924666) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (103122459/134217728:ℚ) (6585527162169,6585527162191) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (111511067/134217728:ℚ) (7454582726169,7454582726187) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw62,![pw75,pw76,pw77,pw78]⟩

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

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw81 := cornerPower qLo qHi (19324949/134217728:ℚ) (463394092933,463394092945) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (36102165/134217728:ℚ) (1247765336735,1247765336756) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (106504171/134217728:ℚ) (6931084426074,6931084426094) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw81,pw82,pw83,pw83]⟩

private def pw84 := cornerPower qLo qHi (1435719/8388608:ℚ) (609446139693,609446139707) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1960007/8388608:ℚ) (998167712735,998167712753) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (6952889/8388608:ℚ) (7426540598067,7426540598085) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (6428601/8388608:ℚ) (6558740517839,6558740517861) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw62,pw15,![pw84,pw85,pw86,pw87]⟩

private def gap7Cap : ℚ := pw79.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt17 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw88 := cornerPower qLo qHi (42296453/268435456:ℚ) (534577463192,534577463205) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (67462277/268435456:ℚ) (1120399642469,1120399642488) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (217750395/268435456:ℚ) (7177234540602,7177234540621) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (209361787/268435456:ℚ) (6743964032922,6743964032943) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw62,pw79,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (49059877/268435456:ℚ) (676266543495,676266543510) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (57448485/268435456:ℚ) (868501254531,868501254549) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (210986971/268435456:ℚ) (6827125704673,6827125704694) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (219375579/268435456:ℚ) (7262322037452,7262322037470) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw79,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw97.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw97 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt22 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw98 := cornerPower qLo qHi (45678165/268435456:ℚ) (603887225710,603887225724) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (62455381/268435456:ℚ) (991495553642,991495553660) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (214368683/268435456:ℚ) (7001372411543,7001372411563) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw79,pw79,![pw98,pw99,pw100,pw100]⟩

private def pw101 := cornerPower qLo qHi (3082795/16777216:ℚ) (682061945979,682061945995) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3607083/16777216:ℚ) (874855795463,874855795480) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (13694421/16777216:ℚ) (7248430787973,7248430787991) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (13170133/16777216:ℚ) (6813547878365,6813547878386) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw79,pw15,![pw101,pw102,pw103,pw104]⟩

private def gap9Cap : ℚ := pw96.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw96 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt21 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def pw105 := cornerPower qLo qHi (411769/2097152:ℚ) (757650888734,757650888750) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1685383/2097152:ℚ) (7071921796027,7071921796047) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw105,pw105,pw106,pw106]⟩

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_leaf box_001111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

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

private def pw107 := cornerPower qLo qHi (308623/8388608:ℚ) (53302690280,53302690285) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3885681/8388608:ℚ) (2953040913604,2953040913631) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (12891535/8388608:ℚ) (19759563745298,19759563745392) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw107,pw108,pw107,pw109]⟩

private def pw110 := cornerPower qLo qHi (3029309/16777216:ℚ) (663401436523,663401436538) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5359299/16777216:ℚ) (1638602865687,1638602865710) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (22136515/16777216:ℚ) (15517173342480,15517173342529) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw110,pw110,pw111,pw112]⟩

private def gap10Cap : ℚ := pw13.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw113 := cornerPower qLo qHi (1382233/8388608:ℚ) (573854995860,573854995874) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (15394983/8388608:ℚ) (26178072947409,26178072947582) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw113,pw113,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (6411021/16777216:ℚ) (2176778518767,2176778518792) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1977587/16777216:ℚ) (337464978969,337464978980) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (27143411/16777216:ℚ) (21437258244160,21437258244273) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw115,pw116,pw116,pw117]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half false false

private def pw118 := cornerPower qLo qHi (1338453/16777216:ℚ) (181771628205,181771628213) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (5532757/16777216:ℚ) (1723453067895,1723453067918) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (7050155/16777216:ℚ) (2530626016537,2530626016564) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (19633067/16777216:ℚ) (12829289949717,12829289949742) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (6323461/33554432:ℚ) (709948800011,709948800027) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (18842363/33554432:ℚ) (4006686615074,4006686615102) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (35619579/33554432:ℚ) (10992897251601,10992897251611) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw122,pw122,pw123,pw124]⟩

private def gap12Cap : ℚ := pw30.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt12 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half false true

private def pw125 := cornerPower qLo qHi (9705173/33554432:ℚ) (1399931627586,1399931627608) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1316565/33554432:ℚ) (59027611673,59027611678) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (15460651/33554432:ℚ) (2928364054770,2928364054797) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (40626475/33554432:ℚ) (13540845944653,13540845944683) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw125,pw126,pw127,pw128]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt28 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 false check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw129 := cornerPower qLo qHi (16293477/67108864:ℚ) (1060763970973,1060763970992) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (7904869/67108864:ℚ) (337094583715,337094583726) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (42426779/67108864:ℚ) (4834714623159,4834714623185) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (67592603/67108864:ℚ) (10114489049661,10114489049665) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw129,pw130,pw131,pw132]⟩

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt15 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw133 := cornerPower qLo qHi (12911765/67108864:ℚ) (733656749308,733656749324) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (45808491/67108864:ℚ) (5459583149420,5459583149445) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (62585707/67108864:ℚ) (8952990998067,8952990998076) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw133,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (29470085/134217728:ℚ) (904514486662,904514486680) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (21081477/134217728:ℚ) (531905672567,531905672580) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (96359035/134217728:ℚ) (5914203350983,5914203351007) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (121524859/134217728:ℚ) (8543133204537,8543133204549) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw30,pw62,![pw136,pw137,pw138,pw139]⟩

private def gap14Cap : ℚ := pw62.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt19 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw140 := cornerPower qLo qHi (26088373/134217728:ℚ) (745618196987,745618197003) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (99740747/134217728:ℚ) (6246536295366,6246536295388) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (116517963/134217728:ℚ) (7992016265450,7992016265465) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw140,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (55823301/268435456:ℚ) (829883170816,829883170833) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (47434693/268435456:ℚ) (641105243616,641105243631) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (204223547/268435456:ℚ) (6483521590412,6483521590434) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (229389371/268435456:ℚ) (7794711002542,7794711002558) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw62,pw79,![pw143,pw144,pw145,pw146]⟩

private def gap15Cap : ℚ := pw79.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt23 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def box_011010101010 : RayRectangle := box_01101010101.half false false

private def pw147 := cornerPower qLo qHi (52441589/268435456:ℚ) (751625656080,751625656096) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (207605259/268435456:ℚ) (6654505116864,6654505116885) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (224382475/268435456:ℚ) (7526779135059,7526779135077) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw79,pw79,![pw147,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (3505509/16777216:ℚ) (836132174175,836132174192) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (2981221/16777216:ℚ) (646787866169,646787866184) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (13271707/16777216:ℚ) (6897023990419,6897023990439) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (13795995/16777216:ℚ) (7333827674711,7333827674729) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw79,pw15,![pw150,pw151,pw152,pw153]⟩

private def gap16Cap : ℚ := pw96.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw96 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101010 : CornerCheck form profiles criticalQ box_011010101010 :=
  cornerCheck_leaf box_011010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt26 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_011010101011 : RayRectangle := box_01101010101.half false true

private def pw154 := cornerPower qLo qHi (1858433/8388608:ℚ) (917432039763,917432039781) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1334145/8388608:ℚ) (542535621293,542535621307) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (6530175/8388608:ℚ) (6723747971931,6723747971952) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (7054463/8388608:ℚ) (7599232036454,7599232036471) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw62,pw15,![pw154,pw155,pw156,pw157]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw97.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw97 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101011 : CornerCheck form profiles criticalQ box_011010101011 :=
  cornerCheck_leaf box_011010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_split box_01101010101 false check_011010101010 check_011010101011

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw158 := cornerPower qLo qHi (1034895/4194304:ℚ) (1088221894564,1088221894583) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (510607/4194304:ℚ) (355169667321,355169667332) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (3159409/4194304:ℚ) (6382104917216,6382104917238) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (3683697/4194304:ℚ) (8140407530699,8140407530713) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw158,pw159,pw160,pw161]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw80.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw80 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt41 pt36 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw162 := cornerPower qLo qHi (311563/1048576:ℚ) (1460962661357,1460962661379) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (49419/1048576:ℚ) (78926129131,78926129136) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (737013/1048576:ℚ) (5718774732505,5718774732529) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (999157/1048576:ℚ) (9263378171265,9263378171273) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw162,pw163,pw164,pw165]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw63.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt42 pt34 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw166 := cornerPower qLo qHi (834483/2097152:ℚ) (2321017043385,2321017043411) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (214093/2097152:ℚ) (268694433059,268694433069) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1262669/2097152:ℚ) (4474749654864,4474749654891) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (2311245/2097152:ℚ) (11665702502698,11665702502714) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw166,pw167,pw168,pw169]⟩

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt43 pt33 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw170 := cornerPower qLo qHi (16468597/33554432:ℚ) (3236672269540,3236672269567) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (8697227/33554432:ℚ) (1176594968397,1176594968417) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (50640267/33554432:ℚ) (19200204664240,19200204664328) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw170,pw171,pw171,pw172]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt33 pt30 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw173 := cornerPower qLo qHi (1257197/2097152:ℚ) (4444052851764,4444052851791) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (839955/2097152:ℚ) (2345185966523,2345185966549) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2937107/2097152:ℚ) (17055479800137,17055479800201) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw173,pw174,pw174,pw175]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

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

private def pw176 := cornerPower qLo qHi (3291989/33554432:ℚ) (252287513806,252287513815) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (21873835/33554432:ℚ) (5075448285141,5075448285167) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (45235029/33554432:ℚ) (16054960116939,16054960116993) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw176,pw177,pw178,pw176]⟩

private def pw179 := cornerPower qLo qHi (3471435/33554432:ℚ) (274429119756,274429119766) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (11860043/33554432:ℚ) (1923667849847,1923667849871) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (38471605/33554432:ℚ) (12420285480516,12420285480537) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (13305781/33554432:ℚ) (2308370278199,2308370278225) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw179,pw180,pw181,pw182]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt47 pt9 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw183 := cornerPower qLo qHi (177283/16777216:ℚ) (7379558955,7379558959) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8565891/16777216:ℚ) (3445675656171,3445675656198) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (24988541/16777216:ℚ) (18803201625806,18803201625889) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw183,pw184,pw185,pw183]⟩

private def pw186 := cornerPower qLo qHi (3558995/16777216:ℚ) (856442302917,856442302934) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (21606829/16777216:ℚ) (14932813294040,14932813294084) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (4829613/16777216:ℚ) (1389441578466,1389441578488) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw186,pw186,pw187,pw188]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt49 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw189 := cornerPower qLo qHi (6853147/33554432:ℚ) (806488198029,806488198045) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (35089893/33554432:ℚ) (10734930392673,10734930392681) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (18312677/33554432:ℚ) (3829639933573,3829639933601) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw189,pw189,pw190,pw191]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt48 pt13 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw192 := cornerPower qLo qHi (10059739/67108864:ℚ) (493951974259,493951974272) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (18448347/67108864:ℚ) (1291568609498,1291568609519) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (65437733/67108864:ℚ) (9608200525241,9608200525247) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (40271909/67108864:ℚ) (4451339398311,4451339398338) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (13441451/67108864:ℚ) (781928816461,781928816477) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (62056021/67108864:ℚ) (8833192098144,8833192098154) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (45278805/67108864:ℚ) (5359864277993,5359864278018) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw196,pw196,pw197,pw198]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt52 pt17 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw199 := cornerPower qLo qHi (23236347/134217728:ℚ) (620620253267,620620253282) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (31624955/134217728:ℚ) (1011561505366,1011561505384) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (119369989/134217728:ℚ) (8304281521527,8304281521541) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (94204165/134217728:ℚ) (5705953344278,5705953344302) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw30,pw62,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (26618059/134217728:ℚ) (769754526504,769754526521) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (115988277/134217728:ℚ) (7934508992753,7934508992768) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (99211061/134217728:ℚ) (6194040013662,6194040013685) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw203,pw203,pw204,pw205]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt54 pt21 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw206 := cornerPower qLo qHi (49589563/268435456:ℚ) (687875579829,687875579844) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (57978171/268435456:ℚ) (881227417213,881227417231) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (227234501/268435456:ℚ) (7678974502466,7678974502482) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (202068677/268435456:ℚ) (6375427765581,6375427765603) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw62,pw79,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (52971275/268435456:ℚ) (763693857829,763693857845) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (223852789/268435456:ℚ) (7498636959559,7498636959577) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (207075573/268435456:ℚ) (6627615130917,6627615130939) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw79,pw79,![pw210,pw210,pw211,pw212]⟩

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt56 pt25 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def pw213 := cornerPower qLo qHi (102295995/536870912:ℚ) (722452302027,722452302043) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (110684603/536870912:ℚ) (818578240819,818578240836) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (442963525/536870912:ℚ) (7373142159905,7373142159923) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (417797701/536870912:ℚ) (6720344179580,6720344179601) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw79,pw96,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (6376947/33554432:ℚ) (719490002733,719490002749) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (6901235/33554432:ℚ) (815475994124,815475994141) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (27177485/33554432:ℚ) (7159975547068,7159975547087) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (26653197/33554432:ℚ) (6942291206758,6942291206778) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw96,pw15,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (105677707/536870912:ℚ) (760670158536,760670158552) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (439581813/536870912:ℚ) (7284126091822,7284126091841) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (422804597/536870912:ℚ) (6848438570265,6848438570286) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw96,pw96,![pw221,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw225 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw225.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw225 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := pw224.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw224 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010100 : CornerCheck form profiles criticalQ box_10010101010100 :=
  cornerCheck_leaf box_10010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def pw226 := cornerPower qLo qHi (109059419/536870912:ℚ) (799610238590,799610238606) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (100670811/536870912:ℚ) (704345370065,704345370081) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (436200101/536870912:ℚ) (7195509710292,7195509710311) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (427811493/536870912:ℚ) (6977423389966,6977423389986) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw96,![pw226,pw227,pw228,pw229]⟩

private def gap22Cap : ℚ := pw224.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw224 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010101 : CornerCheck form profiles criticalQ box_10010101010101 :=
  cornerCheck_leaf box_10010101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt60 pt26 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1001010101010 : CornerCheck form profiles criticalQ box_1001010101010 :=
  cornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def box_10010101010110 : RayRectangle := box_1001010101011.half false false

private def pw230 := cornerPower qLo qHi (54662131/268435456:ℚ) (802690098127,802690098144) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (50467827/268435456:ℚ) (707284531950,707284531966) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (222161933/268435456:ℚ) (7409062560161,7409062560179) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (209579021/268435456:ℚ) (6755058242858,6755058242879) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw96,pw79,![pw230,pw231,pw232,pw233]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw225.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw225 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010110 : CornerCheck form profiles criticalQ box_10010101010110 :=
  cornerCheck_leaf box_10010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt57 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_10010101010111 : RayRectangle := box_1001010101011.half false true

private def box_100101010101110 : RayRectangle := box_10010101010111.half false false

private def pw234 := cornerPower qLo qHi (107368563/536870912:ℚ) (780050516831,780050516847) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (103174259/536870912:ℚ) (732307889666,732307889682) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (437890957/536870912:ℚ) (7239767860369,7239767860388) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (425308045/536870912:ℚ) (6912819949446,6912819949467) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw224,pw96,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (55507559/268435456:ℚ) (822455833002,822455833019) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (49216103/268435456:ℚ) (679682936920,679682936935) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (221316505/268435456:ℚ) (7364424498258,7364424498277) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (210830745/268435456:ℚ) (6819115188669,6819115188689) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw224,pw79,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw243 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap24Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw243.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw243 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010101110 : CornerCheck form profiles criticalQ box_100101010101110 :=
  cornerCheck_leaf box_100101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_100101010101111 : RayRectangle := box_10010101010111.half false true

private def pw244 := cornerPower qLo qHi (56352987/268435456:ℚ) (842398462052,842398462069) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (47964379/268435456:ℚ) (652488975373,652488975388) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (220471077/268435456:ℚ) (7319886071324,7319886071343) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (212082469/268435456:ℚ) (6883394990856,6883394990876) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw15,pw79,![pw244,pw245,pw246,pw247]⟩

private def gap25Cap : ℚ := pw242.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw242 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010101111 : CornerCheck form profiles criticalQ box_100101010101111 :=
  cornerCheck_leaf box_100101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt61 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_10010101010111 : CornerCheck form profiles criticalQ box_10010101010111 :=
  cornerCheck_split box_10010101010111 false check_100101010101110 check_100101010101111

private theorem check_1001010101011 : CornerCheck form profiles criticalQ box_1001010101011 :=
  cornerCheck_split box_1001010101011 false check_10010101010110 check_10010101010111

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw248 := cornerPower qLo qHi (28308915/134217728:ℚ) (848682000686,848682000703) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (24114611/134217728:ℚ) (658208528791,658208528807) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (114297421/134217728:ℚ) (7751963074242,7751963074258) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (101714509/134217728:ℚ) (6443587926162,6443587926185) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw79,pw62,![pw248,pw249,pw250,pw251]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt55 pt57 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def pw252 := cornerPower qLo qHi (29154343/134217728:ℚ) (889202893002,889202893020) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (22862887/134217728:ℚ) (604885127032,604885127046) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (113451993/134217728:ℚ) (7661279350876,7661279350893) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (102966233/134217728:ℚ) (6569721340690,6569721340711) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw96,pw62,![pw252,pw253,pw254,pw255]⟩

private theorem check_1001010101110 : CornerCheck form profiles criticalQ box_1001010101110 :=
  cornerCheck_leaf box_1001010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt66 pt62 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def box_100101010111100 : RayRectangle := box_10010101011110.half false false

private def pw256 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (112970817/536870912:ℚ) (845538077126,845538077143) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (96193601/536870912:ℚ) (655346449194,655346449209) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (449065919/536870912:ℚ) (7534781459819,7534781459836) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (415511487/536870912:ℚ) (6662151925615,6662151925636) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw96,pw256,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (114661673/536870912:ℚ) (865683929368,865683929385) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (93690153/536870912:ℚ) (628520703890,628520703904) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (447375063/536870912:ℚ) (7489864806615,7489864806633) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (418014935/536870912:ℚ) (6725883267982,6725883268003) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw224,pw256,![pw261,pw262,pw263,pw264]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (3/64:ℚ) pw97.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw97 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010111100 : CornerCheck form profiles criticalQ box_100101010111100 :=
  cornerCheck_leaf box_100101010111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt68 pt64 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_100101010111101 : RayRectangle := box_10010101011110.half false true

private def pw265 := cornerPower qLo qHi (116352529/536870912:ℚ) (886004318685,886004318703) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (91186705/536870912:ℚ) (602111033026,602111033040) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (445684207/536870912:ℚ) (7445047348690,7445047348708) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (420518383/536870912:ℚ) (6789838271553,6789838271573) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw256,![pw265,pw266,pw267,pw268]⟩

private theorem check_100101010111101 : CornerCheck form profiles criticalQ box_100101010111101 :=
  cornerCheck_leaf box_100101010111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt69 pt65 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_10010101011110 : CornerCheck form profiles criticalQ box_10010101011110 :=
  cornerCheck_split box_10010101011110 false check_100101010111100 check_100101010111101

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def pw269 := cornerPower qLo qHi (29999771/134217728:ℚ) (930417071427,930417071445) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (21611163/134217728:ℚ) (553243000065,553243000079) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (112606565/134217728:ℚ) (7570990065278,7570990065295) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (104217957/134217728:ℚ) (6696754925389,6696754925410) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw15,pw62,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/64:ℚ) (1/16:ℚ) pw273.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw273 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101011111 : CornerCheck form profiles criticalQ box_10010101011111 :=
  cornerCheck_leaf box_10010101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt67 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1001010101111 : CornerCheck form profiles criticalQ box_1001010101111 :=
  cornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_split box_100101010111 false check_1001010101110 check_1001010101111

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw274 := cornerPower qLo qHi (15132307/67108864:ℚ) (943469333765,943469333783) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (10938003/67108864:ℚ) (564027413619,564027413633) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (60365165/67108864:ℚ) (8454774615570,8454774615582) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (47782253/67108864:ℚ) (5837098319132,5837098319156) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw62,pw30,![pw274,pw275,pw276,pw277]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt53 pt55 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw278 := cornerPower qLo qHi (15977735/67108864:ℚ) (1028368735235,1028368735254) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (9686279/67108864:ℚ) (465204819622,465204819634) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (59519737/67108864:ℚ) (8267867797772,8267867797785) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (49033977/67108864:ℚ) (6081306923732,6081306923756) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw79,pw30,![pw278,pw279,pw280,pw281]⟩

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_leaf box_10010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt72 pt66 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def pw282 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (60264385/268435456:ℚ) (936934814134,936934814152) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (43487169/268435456:ℚ) (558625601931,558625601944) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (233336895/268435456:ℚ) (8008382102711,8008382102726) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (199782463/268435456:ℚ) (6261480368248,6261480368271) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw79,pw282,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (61955241/268435456:ℚ) (978940690883,978940690901) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (40983721/268435456:ℚ) (508520479500,508520479513) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (231646039/268435456:ℚ) (7916598601352,7916598601367) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (202285911/268435456:ℚ) (6386294364467,6386294364489) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw96,pw282,![pw287,pw288,pw289,pw290]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw80.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw80 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111100 : CornerCheck form profiles criticalQ box_1001010111100 :=
  cornerCheck_leaf box_1001010111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt74 pt67 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private def pw291 := cornerPower qLo qHi (63646097/268435456:ℚ) (1021622613834,1021622613853) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (38480273/268435456:ℚ) (460174856879,460174856892) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (229955183/268435456:ℚ) (7825206166178,7825206166194) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (204789359/268435456:ℚ) (6512015230789,6512015230810) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw282,![pw291,pw292,pw293,pw294]⟩

private theorem check_1001010111101 : CornerCheck form profiles criticalQ box_1001010111101 :=
  cornerCheck_leaf box_1001010111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt75 pt71 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_100101011110 : CornerCheck form profiles criticalQ box_100101011110 :=
  cornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def pw295 := cornerPower qLo qHi (16823163/67108864:ℚ) (1115937933824,1115937933843) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (8434555/67108864:ℚ) (373590824735,373590824747) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (58674309/67108864:ℚ) (8082507573107,8082507573121) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (50285701/67108864:ℚ) (6329189879956,6329189879978) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw299.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw299 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011111 : CornerCheck form profiles criticalQ box_100101011111 :=
  cornerCheck_leaf box_100101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt73 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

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

private def pw300 := cornerPower qLo qHi (8544003/33554432:ℚ) (1143910394337,1143910394357) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (4349699/33554432:ℚ) (392353502690,392353502702) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (33399037/33554432:ℚ) (9926697784049,9926697784053) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (20816125/33554432:ℚ) (4692000161771,4692000161798) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw300,pw301,pw302,pw303]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt51 pt53 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw304 := cornerPower qLo qHi (9389431/33554432:ℚ) (1328435318948,1328435318969) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (3097975/33554432:ℚ) (229130924112,229130924121) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (32553609/33554432:ℚ) (9531396941941,9531396941947) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (22067849/33554432:ℚ) (5146984401128,5146984401154) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw62,pw13,![pw304,pw305,pw306,pw307]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt78 pt72 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw308 := cornerPower qLo qHi (10234859/33554432:ℚ) (1522949537816,1522949537838) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (1846251/33554432:ℚ) (100879861925,100879861931) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (31708181/33554432:ℚ) (9142056465178,9142056465187) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (23319573/33554432:ℚ) (5617324193457,5617324193482) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw308,pw309,pw310,pw311]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

private def pw312 := cornerPower qLo qHi (5249851/16777216:ℚ) (1585881911014,1585881911036) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1055547/16777216:ℚ) (124760172982,124760172989) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (19915973/16777216:ℚ) (13123527786880,13123527786907) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (7333061/16777216:ℚ) (2693454480271,2693454480298) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw312,pw313,pw314,pw315]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt50 pt51 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw316 := cornerPower qLo qHi (6095279/16777216:ℚ) (2009325489679,2009325489704) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (196177/16777216:ℚ) (8664402860,8664402863) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (19070545/16777216:ℚ) (12251588430289,12251588430309) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (8584785/16777216:ℚ) (3457729477659,3457729477687) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw316,pw317,pw318,pw319]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw320 := cornerPower qLo qHi (6940707/16777216:ℚ) (2468642612082,2468642612108) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (1447901/16777216:ℚ) (205887494850,205887494859) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (18225117/16777216:ℚ) (11401974936675,11401974936688) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (9836509/16777216:ℚ) (4290230590305,4290230590333) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw320,pw321,pw322,pw323]⟩

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_leaf box_1001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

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

private def pw324 := cornerPower qLo qHi (1911919/8388608:ℚ) (959632021013,959632021031) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (14865297/8388608:ℚ) (24764942911384,24764942911538) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw324,pw324,pw325,pw324]⟩

private def pw326 := cornerPower qLo qHi (3602775/8388608:ℚ) (2619600954077,2619600954104) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (591529/8388608:ℚ) (149477808311,149477808318) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (13174441/8388608:ℚ) (20451242043097,20451242043199) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw326,pw327,pw328,pw327]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt84 pt50 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw329 := cornerPower qLo qHi (4448203/8388608:ℚ) (3658764260848,3658764260876) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1843253/8388608:ℚ) (905583146374,905583146392) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (12329013/8388608:ℚ) (18410543472605,18410543472684) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw329,pw330,pw331,pw330]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt85 pt81 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw332 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (14146257/33554432:ℚ) (2543708463749,2543708463775) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (2630959/33554432:ℚ) (176851480377,176851480385) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (44573999/33554432:ℚ) (15684696928883,15684696928933) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (11019567/33554432:ℚ) (1712124475180,1712124475203) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw13,pw332,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (17527969/33554432:ℚ) (3572823626744,3572823626771) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (7637855/33554432:ℚ) (957679540208,957679540226) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (41192287/33554432:ℚ) (13840962463654,13840962463688) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (16026463/33554432:ℚ) (3100032071606,3100032071634) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw15,pw332,![pw337,pw338,pw339,pw340]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt87 pt83 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw341 := cornerPower qLo qHi (5293631/8388608:ℚ) (4820682894240,4820682894266) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (3094977/8388608:ℚ) (2059016214330,2059016214355) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (11483585/8388608:ℚ) (16450125448903,16450125448961) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw341,pw342,pw343,pw342]⟩

private def pw344 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw344.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw344 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt86 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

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

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def box_11000000000000 : RayRectangle := box_1100000000000.half false false

private def pw345 := cornerPower qLo qHi (6799661/33554432:ℚ) (796534751012,796534751028) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (6275373/33554432:ℚ) (701410727809,701410727824) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (26754771/33554432:ℚ) (6984270837937,6984270837957) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (27279059/33554432:ℚ) (7202435358091,7202435358110) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw96,pw15,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (112441131/536870912:ℚ) (839263159664,839263159681) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (95663915/536870912:ℚ) (649636112600,649636112615) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (432818389/536870912:ℚ) (7107294298477,7107294298497) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw96,pw96,![pw349,pw350,pw351,pw351]⟩

private theorem check_11000000000000 : CornerCheck form profiles criticalQ box_11000000000000 :=
  cornerCheck_leaf box_11000000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt61 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11000000000001 : RayRectangle := box_1100000000000.half false true

private def pw352 := cornerPower qLo qHi (115822843/536870912:ℚ) (879619942276,879619942293) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (90657019/536870912:ℚ) (596576977995,596576978009) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (429436677/536870912:ℚ) (7019481153697,7019481153716) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (437825285/536870912:ℚ) (7238047026886,7238047026905) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw79,pw96,![pw352,pw353,pw354,pw355]⟩

private theorem check_11000000000001 : CornerCheck form profiles criticalQ box_11000000000001 :=
  cornerCheck_leaf box_11000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt91 pt40 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_split box_1100000000000 false check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def box_11000000000010 : RayRectangle := box_1100000000001.half false false

private def box_110000000000100 : RayRectangle := box_11000000000010.half false false

private def pw356 := cornerPower qLo qHi (110750275/536870912:ℚ) (819348164312,819348164329) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (98167363/536870912:ℚ) (676786696519,676786696534) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (434509245/536870912:ℚ) (7151351802423,7151351802442) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (430314941/536870912:ℚ) (7042248351575,7042248351595) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw224,pw96,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (57198415/268435456:ℚ) (862516878905,862516878922) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (46712655/268435456:ℚ) (625707029919,625707029934) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (219625649/268435456:ℚ) (7275447437754,7275447437772) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (213334193/268435456:ℚ) (6947897102566,6947897102586) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw224,pw79,![pw360,pw361,pw362,pw363]⟩

private def gap32Cap : ℚ := pw242.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_uniform pw242 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000000000100 : CornerCheck form profiles criticalQ box_110000000000100 :=
  cornerCheck_leaf box_110000000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt65 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_110000000000101 : RayRectangle := box_11000000000010.half false true

private def pw364 := cornerPower qLo qHi (58043843/268435456:ℚ) (882810000434,882810000452) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (45460931/268435456:ℚ) (599341648117,599341648132) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (218780221/268435456:ℚ) (7231108756802,7231108756821) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (214585917/268435456:ℚ) (7012620981494,7012620981514) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw96,pw79,![pw364,pw365,pw366,pw367]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw243.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw243 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000000000101 : CornerCheck form profiles criticalQ box_110000000000101 :=
  cornerCheck_leaf box_110000000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt94 pt91 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000000000010 : CornerCheck form profiles criticalQ box_11000000000010 :=
  cornerCheck_split box_11000000000010 false check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half false true

private def pw368 := cornerPower qLo qHi (59734699/268435456:ℚ) (923916136341,923916136359) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (42957483/268435456:ℚ) (547879656789,547879656803) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (217089365/268435456:ℚ) (7142731894138,7142731894157) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw79,pw79,![pw368,pw369,pw370,pw370]⟩

private theorem check_11000000000011 : CornerCheck form profiles criticalQ box_11000000000011 :=
  cornerCheck_leaf box_11000000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt95 pt92 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_split box_1100000000001 false check_11000000000010 check_11000000000011

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def box_1100000000010 : RayRectangle := box_110000000001.half true false

private def pw371 := cornerPower qLo qHi (122586267/536870912:ℚ) (962411020091,962411020110) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (80643227/536870912:ℚ) (495561137312,495561137325) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (422673253/536870912:ℚ) (6845066926903,6845066926923) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (447839077/536870912:ℚ) (7502181212431,7502181212449) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw62,pw96,![pw371,pw372,pw373,pw374]⟩

private theorem check_1100000000010 : CornerCheck form profiles criticalQ box_1100000000010 :=
  cornerCheck_leaf box_1100000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt92 pt41 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1100000000011 : RayRectangle := box_110000000001.half true true

private def pw375 := cornerPower qLo qHi (63116411/268435456:ℚ) (1008179602554,1008179602572) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (37950587/268435456:ℚ) (450175620149,450175620161) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (213707653/268435456:ℚ) (6967184705069,6967184705089) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (222096261/268435456:ℚ) (7405591554685,7405591554703) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw62,pw79,![pw375,pw376,pw377,pw378]⟩

private theorem check_1100000000011 : CornerCheck form profiles criticalQ box_1100000000011 :=
  cornerCheck_leaf box_1100000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_split box_110000000001 true check_1100000000010 check_1100000000011

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def pw379 := cornerPower qLo qHi (118043385/536870912:ℚ) (906498187812,906498187830) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (88683257/536870912:ℚ) (576122140845,576122140859) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (443993351/536870912:ℚ) (7400329242063,7400329242081) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (423021831/536870912:ℚ) (6854016382731,6854016382751) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw224,pw256,![pw379,pw380,pw381,pw382]⟩

private theorem check_110000000010000 : CornerCheck form profiles criticalQ box_110000000010000 :=
  cornerCheck_leaf box_110000000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt70 pt94 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private def pw383 := cornerPower qLo qHi (119734241/536870912:ℚ) (927164501006,927164501023) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (86179809/536870912:ℚ) (550558918039,550558918053) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (442302495/536870912:ℚ) (7355710643592,7355710643610) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (425525279/536870912:ℚ) (6918417052565,6918417052585) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw96,pw256,![pw383,pw384,pw385,pw386]⟩

private theorem check_110000000010001 : CornerCheck form profiles criticalQ box_110000000010001 :=
  cornerCheck_leaf box_110000000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt99 pt95 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11000000001000 : CornerCheck form profiles criticalQ box_11000000001000 :=
  cornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private def pw387 := cornerPower qLo qHi (30845199/134217728:ℚ) (972316357707,972316357726) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (20359439/134217728:ℚ) (503321929849,503321929862) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (111761137/134217728:ℚ) (7481096443851,7481096443869) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (105469681/134217728:ℚ) (6824684177014,6824684177034) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw96,pw62,![pw387,pw388,pw389,pw390]⟩

private theorem check_11000000001001 : CornerCheck form profiles criticalQ box_11000000001001 :=
  cornerCheck_leaf box_11000000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1100000000100 : CornerCheck form profiles criticalQ box_1100000000100 :=
  cornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def box_11000000001010 : RayRectangle := box_1100000000101.half true false

private def pw391 := cornerPower qLo qHi (123115953/536870912:ℚ) (969010419843,969010419861) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (81172913/536870912:ℚ) (500730054734,500730054747) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (438920783/536870912:ℚ) (7266772602802,7266772602821) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (430532175/536870912:ℚ) (7047883895215,7047883895234) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw79,pw256,![pw391,pw392,pw393,pw394]⟩

private theorem check_11000000001010 : CornerCheck form profiles criticalQ box_11000000001010 :=
  cornerCheck_leaf box_11000000001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt100 pt96 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11000000001011 : RayRectangle := box_1100000000101.half true true

private def pw395 := cornerPower qLo qHi (31690627/134217728:ℚ) (1014892893470,1014892893489) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (19107715/134217728:ℚ) (455165104384,455165104396) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (110915709/134217728:ℚ) (7391599726099,7391599726117) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (106721405/134217728:ℚ) (6953504668216,6953504668236) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw79,pw62,![pw395,pw396,pw397,pw398]⟩

private theorem check_11000000001011 : CornerCheck form profiles criticalQ box_11000000001011 :=
  cornerCheck_leaf box_11000000001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1100000000101 : CornerCheck form profiles criticalQ box_1100000000101 :=
  cornerCheck_split box_1100000000101 true check_11000000001010 check_11000000001011

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw399 := cornerPower qLo qHi (33381483/134217728:ℚ) (1102047756528,1102047756547) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (16604267/134217728:ℚ) (364337276200,364337276211) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (109224853/134217728:ℚ) (7213802026575,7213802026593) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw399,pw400,pw401,pw401]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt103 pt98 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def box_11000000010 : RayRectangle := box_1100000001.half true false

private def pw402 := cornerPower qLo qHi (69879835/268435456:ℚ) (1184700101378,1184700101398) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (27936795/268435456:ℚ) (277022805001,277022805011) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (206944229/268435456:ℚ) (6620953553857,6620953553879) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (232110053/268435456:ℚ) (7941747450704,7941747450719) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw30,pw79,![pw402,pw403,pw404,pw405]⟩

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_leaf box_11000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt98 pt42 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000000011 : RayRectangle := box_1100000001.half true true

private def pw406 := cornerPower qLo qHi (36763195/134217728:ℚ) (1284169712789,1284169712810) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (11597371/134217728:ℚ) (206286639783,206286639791) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (105843141/134217728:ℚ) (6863025521378,6863025521398) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (114231749/134217728:ℚ) (7744904751661,7744904751677) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw30,pw62,![pw406,pw407,pw408,pw409]⟩

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_leaf box_11000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 true check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def pw410 := cornerPower qLo qHi (65336953/268435456:ℚ) (1064973068804,1064973068823) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (35976825/268435456:ℚ) (413635413399,413635413410) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (228264327/268435456:ℚ) (7734205988088,7734205988105) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (207292807/268435456:ℚ) (6638638349370,6638638349392) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw96,pw282,![pw410,pw411,pw412,pw413]⟩

private theorem check_1100000010000 : CornerCheck form profiles criticalQ box_1100000010000 :=
  cornerCheck_leaf box_1100000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt76 pt101 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private def pw414 := cornerPower qLo qHi (67027809/268435456:ℚ) (1108984818977,1108984818997) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (33473377/268435456:ℚ) (368953343469,368953343480) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (226573471/268435456:ℚ) (7643599270439,7643599270456) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (209796255/268435456:ℚ) (6766159181570,6766159181591) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw79,pw282,![pw414,pw415,pw416,pw417]⟩

private theorem check_1100000010001 : CornerCheck form profiles criticalQ box_1100000010001 :=
  cornerCheck_leaf box_1100000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt107 pt103 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_110000001000 : CornerCheck form profiles criticalQ box_110000001000 :=
  cornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def pw418 := cornerPower qLo qHi (17668591/67108864:ℚ) (1206120368936,1206120368956) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (7182831/67108864:ℚ) (289613547756,289613547766) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (57828881/67108864:ℚ) (7898703152279,7898703152295) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (51537425/67108864:ℚ) (6580708941515,6580708941537) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw79,pw30,![pw418,pw419,pw420,pw421]⟩

private theorem check_110000001001 : CornerCheck form profiles criticalQ box_110000001001 :=
  cornerCheck_leaf box_110000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt77 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw422 := cornerPower qLo qHi (18514019/67108864:ℚ) (1298863368907,1298863368928) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (5931107/67108864:ℚ) (213802888151,213802888159) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (56983453/67108864:ℚ) (7716463935745,7716463935761) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (52789149/67108864:ℚ) (6835827186395,6835827186416) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw62,pw30,![pw422,pw423,pw424,pw425]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt109 pt104 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw426 := cornerPower qLo qHi (20204875/67108864:ℚ) (1491837274869,1491837274891) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (3427659/67108864:ℚ) (89654796878,89654796884) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (55292597/67108864:ℚ) (7356719707115,7356719707133) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw426,pw427,pw428,pw428]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt110 pt106 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw429 := cornerPower qLo qHi (23586587/67108864:ℚ) (1906536373705,1906536373730) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (1579237/67108864:ℚ) (26251488111,26251488115) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (51910885/67108864:ℚ) (6656450042941,6656450042962) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (60299493/67108864:ℚ) (8440200686743,8440200686756) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw429,pw430,pw431,pw432]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt111 pt43 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw433 := cornerPower qLo qHi (11080287/33554432:ℚ) (1727101321970,1727101321994) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (594527/33554432:ℚ) (16742259268,16742259272) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (30862753/33554432:ℚ) (8758741814976,8758741814987) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (24571297/33554432:ℚ) (6102671672731,6102671672755) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw62,pw13,![pw433,pw434,pw435,pw436]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt80 pt110 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw437 := cornerPower qLo qHi (11925715/33554432:ℚ) (1940577916104,1940577916129) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (657197/33554432:ℚ) (19624470818,19624470822) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (30017325/33554432:ℚ) (8381520970760,8381520970773) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (25823021/33554432:ℚ) (6602704465234,6602704465255) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw437,pw438,pw439,pw440]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt113 pt111 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw441 := cornerPower qLo qHi (13616571/33554432:ℚ) (2394409909191,2394409909217) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (3160645/33554432:ℚ) (236520838472,236520838481) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (28326469/33554432:ℚ) (7645646245627,7645646245644) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw441,pw442,pw443,pw443]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt114 pt112 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw444 := cornerPower qLo qHi (30350011/67108864:ℚ) (2843076747630,2843076747657) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (11593029/67108864:ℚ) (618492726639,618492726653) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (45147461/67108864:ℚ) (5335242506560,5335242506585) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (70313285/67108864:ℚ) (10767314035073,10767314035081) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw444,pw445,pw446,pw447]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt112 pt44 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw448 := cornerPower qLo qHi (16998283/33554432:ℚ) (3403215964762,3403215964789) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (8167541/33554432:ℚ) (1065060261294,1065060261313) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (24944757/33554432:ℚ) (6250336593458,6250336593481) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (33333365/33554432:ℚ) (9895779158034,9895779158038) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw448,pw449,pw450,pw451]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw452 := cornerPower qLo qHi (7786135/16777216:ℚ) (2961943195622,2961943195649) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (2699625/16777216:ℚ) (552668448814,552668448828) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (17379689/16777216:ℚ) (10575111656020,10575111656027) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (11088233/16777216:ℚ) (5187194391683,5187194391709) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw452,pw453,pw454,pw455]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt83 pt114 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw456 := cornerPower qLo qHi (8631563/16777216:ℚ) (3487639263300,3487639263328) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (3951349/16777216:ℚ) (1010843579284,1010843579303) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (16534261/16777216:ℚ) (9771451771666,9771451771670) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (12339957/16777216:ℚ) (6145484067044,6145484067067) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw456,pw457,pw458,pw459]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw460 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (30879697/67108864:ℚ) (2922121521922,2922121521949) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (11063343/67108864:ℚ) (574305723451,574305723465) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (61394991/67108864:ℚ) (8684524363654,8684524363666) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (53006383/67108864:ℚ) (6880466273986,6880466274006) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw13,pw460,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower qLo qHi (37643121/67108864:ℚ) (3999677805669,3999677805697) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (21077135/67108864:ℚ) (1595196137935,1595196137958) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (54631567/67108864:ℚ) (7217809674216,7217809674235) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (63020175/67108864:ℚ) (9051698423407,9051698423416) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw3,pw460,![pw465,pw466,pw467,pw468]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw31.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt120 pt117 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw469 := cornerPower qLo qHi (34261409/67108864:ℚ) (3445332177213,3445332177241) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (16070239/67108864:ℚ) (1037821249751,1037821249770) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (58013279/67108864:ℚ) (7938659968007,7938659968022) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw460,pw460,![pw469,pw470,pw471,pw471]⟩

private def pw472 := cornerPower qLo qHi (9476991/16777216:ℚ) (4044370730494,4044370730521) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (5203073/16777216:ℚ) (1563543626954,1563543626977) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (15688833/16777216:ℚ) (8991480814555,8991480814565) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (13591681/16777216:ℚ) (7162429715826,7162429715845) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw460,pw3,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw476.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw476 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt119 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw477 := cornerPower qLo qHi (10322419/16777216:ℚ) (4630954634135,4630954634162) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (6454797/16777216:ℚ) (2200383723622,2200383723648) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (14843405/16777216:ℚ) (8235720815737,8235720815751) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw477,pw478,pw479,pw479]⟩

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

private def pw480 := cornerPower qLo qHi (65365/131072:ℚ) (3319558630604,3319558630631) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (32939/131072:ℚ) (1120315279286,1120315279306) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (65707/131072:ℚ) (3347129076665,3347129076692) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (164011/131072:ℚ) (14266478415574,14266478415611) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw332,pw15,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (37113435/67108864:ℚ) (3910843175702,3910843175730) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (21606821/67108864:ℚ) (1659200503436,1659200503459) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (38384037/67108864:ℚ) (4125169102099,4125169102127) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (80327077/67108864:ℚ) (13297106995535,13297106995563) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw332,pw30,![pw484,pw485,pw486,pw487]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt116 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half true true

private def pw488 := cornerPower qLo qHi (20379995/33554432:ℚ) (4537148543355,4537148543382) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (13174437/33554432:ℚ) (2272359133506,2272359133532) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (21563045/33554432:ℚ) (4961627027066,4961627027093) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (38340261/33554432:ℚ) (12353144694972,12353144694992) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw332,pw13,![pw488,pw489,pw490,pw491]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 true check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half false true

private def pw492 := cornerPower qLo qHi (23761707/33554432:ℚ) (5787061472018,5787061472042) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (18181333/33554432:ℚ) (3786196671762,3786196671790) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (43347157/33554432:ℚ) (15005996203858,15005996203902) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw492,pw493,pw493,pw494]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt127 pt46 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw495 := cornerPower qLo qHi (44406545/67108864:ℚ) (5197135911448,5197135911474) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (31090927/67108864:ℚ) (2953865915626,2953865915653) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (47868143/67108864:ℚ) (5853737049736,5853737049760) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (73033967/67108864:ℚ) (11435086467484,11435086467497) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw332,pw460,![pw495,pw496,pw497,pw498]⟩

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_leaf box_1101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt121 pt127 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half true true

private def pw499 := cornerPower qLo qHi (12013275/16777216:ℚ) (5889626487739,5889626487763) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (8958245/16777216:ℚ) (3699155063144,3699155063172) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (13152549/16777216:ℚ) (6799135018646,6799135018667) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (17346853/16777216:ℚ) (10543461775011,10543461775018) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw332,pw3,![pw499,pw500,pw501,pw502]⟩

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_leaf box_1101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt124 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half true false

private def pw503 := cornerPower qLo qHi (51169969/67108864:ℚ) (6506498195227,6506498195249) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (41104719/67108864:ℚ) (4598118721630,4598118721657) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (83047759/67108864:ℚ) (14017971020164,14017971020199) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw0,pw460,![pw503,pw504,pw504,pw505]⟩

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_leaf box_1101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt129 pt128 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half true true

private def pw506 := cornerPower qLo qHi (13704131/16777216:ℚ) (7256578367158,7256578367177) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (11461693/16777216:ℚ) (5466816206450,5466816206475) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (19850301/16777216:ℚ) (13055005940886,13055005940913) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw506,pw507,pw507,pw508]⟩

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_leaf box_1101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 true check_1101110 check_1101111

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

private def pw509 := cornerPower qLo qHi (19218825/33554432:ℚ) (4134305132945,4134305132972) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (10141303/33554432:ℚ) (1500944093216,1500944093238) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (39501431/33554432:ℚ) (12951351738758,12951351738784) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (18529911/33554432:ℚ) (3901892727552,3901892727580) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw30,pw332,![pw509,pw510,pw511,pw512]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt88 pt118 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw513 := cornerPower qLo qHi (20909681/33554432:ℚ) (4725467327271,4725467327297) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (12644751/33554432:ℚ) (2129266944053,2129266944078) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (37810575/33554432:ℚ) (12083744356749,12083744356767) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (21033359/33554432:ℚ) (4769844421872,4769844421899) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw13,pw332,![pw513,pw514,pw515,pw516]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt133 pt119 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw517 := cornerPower qLo qHi (5716345/8388608:ℚ) (5444907034633,5444907034658) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (3720839/8388608:ℚ) (2756960473739,2756960473766) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (11060871/8388608:ℚ) (15500763429993,15500763430042) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw517,pw518,pw519,pw518]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt89 pt133 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw520 := cornerPower qLo qHi (6139059/8388608:ℚ) (6096743964057,6096743964080) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (4346701/8388608:ℚ) (3527324752881,3527324752909) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (10638157/8388608:ℚ) (14572393022080,14572393022120) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw520,pw521,pw522,pw521]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt135 pt134 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw523 := cornerPower qLo qHi (22600537/33554432:ℚ) (5345287755966,5345287755992) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (15148199/33554432:ℚ) (2835120755700,2835120755727) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (36119719/33554432:ℚ) (11238543667310,11238543667322) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (23536807/33554432:ℚ) (5700488284736,5700488284761) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw460,pw332,![pw523,pw524,pw525,pw526]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt134 pt123 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw527 := cornerPower qLo qHi (24291393/33554432:ℚ) (5992854989092,5992854989116) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (17651647/33554432:ℚ) (3612862874621,3612862874648) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (34428863/33554432:ℚ) (10416179406134,10416179406139) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (26040255/33554432:ℚ) (6690957088199,6690957088220) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw3,pw332,![pw527,pw528,pw529,pw530]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt137 pt124 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw531 := cornerPower qLo qHi (6561773/8388608:ℚ) (6775387109767,6775387109788) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (4972563/8388608:ℚ) (4365558283158,4365558283186) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (10215443/8388608:ℚ) (13665356596888,13665356596920) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw460,pw0,![pw531,pw532,pw533,pw532]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt136 pt137 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half false true

private def pw534 := cornerPower qLo qHi (6984487/8388608:ℚ) (7480105013710,7480105013728) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (5598425/8388608:ℚ) (5267960247557,5267960247582) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (9792729/8388608:ℚ) (12780016350465,12780016350489) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw534,pw535,pw536,pw535]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt139 pt138 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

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

private def pw537 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (44936231/67108864:ℚ) (5295733115855,5295733115880) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (30561241/67108864:ℚ) (2874502568438,2874502568465) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (64115673/67108864:ℚ) (9302354526744,9302354526752) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (55727065/67108864:ℚ) (7448550827008,7448550827026) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw3,pw537,![pw538,pw539,pw540,pw541]⟩

private def pw542 := cornerPower qLo qHi (11167847/16777216:ℚ) (5246349028034,5246349028060) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (7706521/16777216:ℚ) (2914084526911,2914084526939) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (13997977/16777216:ℚ) (7504735255495,7504735255513) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (16095129/16777216:ℚ) (9363330712010,9363330712017) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw537,pw3,![pw542,pw543,pw544,pw545]⟩

private def pw546 := cornerPower qLo qHi (48317943/67108864:ℚ) (5941157992058,5941157992082) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (35568137/67108864:ℚ) (3655915003248,3655915003275) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (60733961/67108864:ℚ) (8536790038155,8536790038167) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw537,pw537,![pw546,pw547,pw548,pw548]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_leaf box_11110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw549 := cornerPower qLo qHi (51699655/67108864:ℚ) (6613571366910,6613571366932) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (40575033/67108864:ℚ) (4504560254728,4504560254755) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (57352249/67108864:ℚ) (7795767981280,7795767981296) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (65740857/67108864:ℚ) (9678838909332,9678838909337) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw332,pw537,![pw549,pw550,pw551,pw552]⟩

private def pw553 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw553.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw553 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_leaf box_11110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt143 pt130 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw554 := cornerPower qLo qHi (25982249/33554432:ℚ) (6667349490708,6667349490729) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (20155095/33554432:ℚ) (4458047682744,4458047682771) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (32738007/33554432:ℚ) (9617110785193,9617110785199) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (28543703/33554432:ℚ) (7738787173803,7738787173820) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw537,pw332,![pw554,pw555,pw556,pw557]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_leaf box_11110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt138 pt143 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def pw558 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (100282441/134217728:ℚ) (6300391597735,6300391597758) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (75878327/134217728:ℚ) (4049647785783,4049647785811) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (126209975/134217728:ℚ) (9071013667898,9071013667907) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (117821367/134217728:ℚ) (8134176434183,8134176434197) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw537,pw558,![pw559,pw560,pw561,pw562]⟩

private def pw563 := cornerPower qLo qHi (107045865/134217728:ℚ) (6987041205595,6987041205614) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (85892119/134217728:ℚ) (4928838778524,4928838778550) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (119446551/134217728:ℚ) (8312724984959,8312724984973) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (127835159/134217728:ℚ) (9256842612801,9256842612809) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw332,pw558,![pw563,pw564,pw565,pw566]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw553.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw553 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_leaf box_111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt146 pt144 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half true true

private def pw567 := cornerPower qLo qHi (27673105/33554432:ℚ) (7368028843789,7368028843807) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (22658543/33554432:ℚ) (5367048313460,5367048313486) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (31047151/33554432:ℚ) (8841830121212,8841830121222) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw332,pw332,![pw567,pw568,pw569,pw569]⟩

private def pw570 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw570.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw570 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_leaf box_111100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt145 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 true check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def box_11110100 : RayRectangle := box_1111010.half false false

private def pw571 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (12858703/16777216:ℚ) (6559954153962,6559954153984) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (10209969/16777216:ℚ) (4551250760964,4551250760991) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (12307121/16777216:ℚ) (6119585637407,6119585637431) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (18598577/16777216:ℚ) (11774504447115,11774504447131) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw571,pw3,![pw572,pw573,pw574,pw575]⟩

private def pw576 := cornerPower qLo qHi (55081367/67108864:ℚ) (7312225238216,7312225238234) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (45581929/67108864:ℚ) (5416847487269,5416847487294) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (53970537/67108864:ℚ) (7079879380733,7079879380753) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (70747753/67108864:ℚ) (10872954494177,10872954494186) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw571,pw537,![pw576,pw577,pw578,pw579]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw344.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw344 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_leaf box_11110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt144 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11110101 : RayRectangle := box_1111010.half false true

private def pw580 := cornerPower qLo qHi (58463079/67108864:ℚ) (8036437917072,8036437917087) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (50588825/67108864:ℚ) (6389766818336,6389766818358) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (75754649/67108864:ℚ) (12117572595321,12117572595340) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw0,pw537,![pw580,pw581,pw581,pw582]⟩

private def pw583 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw583.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw583 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_leaf box_11110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt150 pt132 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 false check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def box_111101100 : RayRectangle := box_11110110.half true false

private def pw584 := cornerPower qLo qHi (113809289/134217728:ℚ) (7699556183378,7699556183395) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (95905911/134217728:ℚ) (5870184191356,5870184191380) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (112683127/134217728:ℚ) (7579150392502,7579150392519) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (137848951/134217728:ℚ) (10432187730799,10432187730805) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw571,pw558,![pw584,pw585,pw586,pw587]⟩

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_leaf box_111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt147 pt150 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111101101 : RayRectangle := box_11110110.half true true

private def pw588 := cornerPower qLo qHi (29363961/33554432:ℚ) (8094216127377,8094216127392) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (25161991/33554432:ℚ) (6336828282814,6336828282836) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (29356295/33554432:ℚ) (8090867130056,8090867130070) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (33550599/33554432:ℚ) (9998189521345,9998189521348) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw571,pw332,![pw588,pw589,pw590,pw591]⟩

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_leaf box_111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt148 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 true check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half false true

private def pw592 := cornerPower qLo qHi (31054817/33554432:ℚ) (8845290627006,8845290627016) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (27665439/33554432:ℚ) (7364794054159,7364794054178) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (36054047/33554432:ℚ) (11206174327723,11206174327734) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw0,pw332,![pw592,pw593,pw593,pw594]⟩

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_leaf box_11110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt153 pt151 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def box_11111000 : RayRectangle := box_1111100.half true false

private def pw595 := cornerPower qLo qHi (52229341/67108864:ℚ) (6721288184471,6721288184492) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (40045347/67108864:ℚ) (4411713529288,4411713529315) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (73599779/67108864:ℚ) (11575816770539,11575816770554) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (48433955/67108864:ℚ) (5963783031532,5963783031555) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw3,pw571,![pw595,pw596,pw597,pw598]⟩

private def pw599 := cornerPower qLo qHi (55611053/67108864:ℚ) (7423988872160,7423988872177) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (45052243/67108864:ℚ) (5317419095571,5317419095597) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (70218067/67108864:ℚ) (10744212759675,10744212759684) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (53440851/67108864:ℚ) (6970065696969,6970065696989) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw537,pw571,![pw599,pw600,pw601,pw602]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt155 pt145 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half true true

private def pw603 := cornerPower qLo qHi (7407201/8388608:ℚ) (8210230121686,8210230121700) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (6224287/8388608:ℚ) (6231439734831,6231439734854) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (9370015/8388608:ℚ) (11916756346659,11916756346676) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw537,pw0,![pw603,pw604,pw605,pw604]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt140 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 true check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw606 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (107575551/134217728:ℚ) (7041917976487,7041917976507) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (85362433/134217728:ℚ) (4880749964319,4880749964346) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (135694081/134217728:ℚ) (10174900954137,10174900954141) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (110528257/134217728:ℚ) (7350717162626,7350717162644) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw537,pw606,![pw607,pw608,pw609,pw610]⟩

private def pw611 := cornerPower qLo qHi (114338975/134217728:ℚ) (7756430458062,7756430458078) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (95376225/134217728:ℚ) (5818881377102,5818881377126) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (128930657/134217728:ℚ) (9382888603800,9382888603807) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (120542049/134217728:ℚ) (8433885841512,8433885841525) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw332,pw606,![pw611,pw612,pw613,pw614]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw344.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw344 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_leaf box_111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt158 pt148 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw615 := cornerPower qLo qHi (58992765/67108864:ℚ) (8152146957165,8152146957179) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (50059139/67108864:ℚ) (6284052469393,6284052469416) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (66836355/67108864:ℚ) (9935715901939,9935715901943) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (58447747/67108864:ℚ) (8033097763787,8033097763802) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw332,pw571,![pw615,pw616,pw617,pw618]⟩

private def pw619 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw619.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw619 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_leaf box_111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt156 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw620 := cornerPower qLo qHi (7829915/8388608:ℚ) (8965149802464,8965149802474) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (6850149/8388608:ℚ) (7253361725602,7253361725621) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (8947301/8388608:ℚ) (11075984871872,11075984871883) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw332,pw0,![pw620,pw621,pw622,pw621]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_leaf box_11111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt157 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw623 := cornerPower qLo qHi (121102399/134217728:ℚ) (8496109739553,8496109739565) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (105390017/134217728:ℚ) (6816515719357,6816515719378) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (122167233/134217728:ℚ) (8614818392319,8614818392331) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (130555841/134217728:ℚ) (9571035612495,9571035612501) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw571,pw606,![pw623,pw624,pw625,pw626]⟩

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt159 pt153 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def box_1111110010 : RayRectangle := box_111111001.half false false

private def pw627 := cornerPower qLo qHi (117720687/134217728:ℚ) (8123162482675,8123162482689) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (100383121/134217728:ℚ) (6310420013606,6310420013629) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (125548945/134217728:ℚ) (8995827834165,8995827834175) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw606,pw606,![pw627,pw628,pw629,pw629]⟩

private def pw630 := cornerPower qLo qHi (60683621/67108864:ℚ) (8525577862645,8525577862657) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (52562587/67108864:ℚ) (6789385642664,6789385642685) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (65145499/67108864:ℚ) (9540280856163,9540280856169) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (60951195/67108864:ℚ) (8585236677936,8585236677948) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw606,pw571,![pw630,pw631,pw632,pw633]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_leaf box_1111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt160 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half false true

private def pw634 := cornerPower qLo qHi (62374477/67108864:ℚ) (8905145789262,8905145789272) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (55066035/67108864:ℚ) (7308999513567,7308999513586) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (63454643/67108864:ℚ) (9150804721604,9150804721612) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw571,pw571,![pw634,pw635,pw636,pw636]⟩

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_leaf box_1111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt162 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 false check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw637 := cornerPower qLo qHi (127865823/134217728:ℚ) (9260362192700,9260362192708) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (115403809/134217728:ℚ) (7871232165182,7871232165198) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (140569633/134217728:ℚ) (10760405242838,10760405242846) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw606,![pw637,pw638,pw638,pw639]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt162 pt154 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def box_1111110110 : RayRectangle := box_111111011.half false false

private def pw640 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (124484111/134217728:ℚ) (8875199585359,8875199585369) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (110396913/134217728:ℚ) (7336877209325,7336877209343) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (118785521/134217728:ℚ) (8239929257314,8239929257327) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (135562737/134217728:ℚ) (10159295531632,10159295531636) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw640,pw606,![pw641,pw642,pw643,pw644]⟩

private def pw645 := cornerPower qLo qHi (64065333/67108864:ℚ) (9290781122280,9290781122287) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (57569483/67108864:ℚ) (7842620813839,7842620813854) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (61763787/67108864:ℚ) (8767352904313,8767352904324) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (65958091/67108864:ℚ) (9729579326263,9729579326268) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw640,pw571,![pw645,pw646,pw647,pw648]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw583.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw583 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110110 : CornerCheck form profiles criticalQ box_1111110110 :=
  cornerCheck_leaf box_1111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt165 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1111110111 : RayRectangle := box_111111011.half false true

private def pw649 := cornerPower qLo qHi (65756189/67108864:ℚ) (9682416868044,9682416868049) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (60072931/67108864:ℚ) (8389993324884,8389993324897) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (68461539/67108864:ℚ) (10321350020810,10321350020816) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw0,pw571,![pw649,pw650,pw650,pw651]⟩

private def pw652 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw652.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw652 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110111 : CornerCheck form profiles criticalQ box_1111110111 :=
  cornerCheck_leaf box_1111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt168 pt166 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_split box_111111011 false check_1111110110 check_1111110111

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw653 := cornerPower qLo qHi (121632085/134217728:ℚ) (8555083625334,8555083625346) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (104860331/134217728:ℚ) (6762295518215,6762295518235) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (138414763/134217728:ℚ) (10500136851583,10500136851589) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (113248939/134217728:ℚ) (7639557728948,7639557728965) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw332,pw640,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (125013797/134217728:ℚ) (8935129205877,8935129205887) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (109867227/134217728:ℚ) (7281161005933,7281161005952) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (135033051/134217728:ℚ) (10096451522948,10096451522952) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (118255835/134217728:ℚ) (8181768463734,8181768463748) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw606,pw640,![pw657,pw658,pw659,pw660]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt170 pt164 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw661 := cornerPower qLo qHi (128395509/134217728:ℚ) (9321236853753,9321236853760) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (114874123/134217728:ℚ) (7814047934134,7814047934150) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (131651339/134217728:ℚ) (9698637330999,9698637331004) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (123262731/134217728:ℚ) (8737578741242,8737578741253) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw571,pw640,![pw661,pw662,pw663,pw664]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt171 pt165 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def pw665 := cornerPower qLo qHi (1005159/1048576:ℚ) (9351729355594,9351729355602) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (895385/1048576:ℚ) (7785513562857,7785513562874) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (1091993/1048576:ℚ) (10664167208661,10664167208668) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw606,pw0,![pw665,pw666,pw667,pw666]⟩

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_leaf box_1111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt161 pt171 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def pw668 := cornerPower qLo qHi (8252629/8388608:ℚ) (9744299054627,9744299054631) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (7476011/8388608:ℚ) (8331442964239,8331442964253) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (8524587/8388608:ℚ) (10258137165282,10258137165287) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw571,pw0,![pw668,pw669,pw670,pw669]⟩

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_leaf box_1111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt173 pt172 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def pw671 := cornerPower qLo qHi (131777221/134217728:ℚ) (9713339773459,9713339773464) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (119881019/134217728:ℚ) (8360699228276,8360699228289) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (128269627/134217728:ℚ) (9306756413534,9306756413542) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw640,pw640,![pw671,pw672,pw673,pw673]⟩

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_leaf box_1111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt172 pt168 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw674 := cornerPower qLo qHi (135158933/134217728:ℚ) (10111373614259,10111373614263) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (124887915/134217728:ℚ) (8920873209545,8920873209555) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (133276523/134217728:ℚ) (9889082314245,9889082314249) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw0,pw640,![pw674,pw675,pw675,pw676]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_leaf box_1111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt175 pt169 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw677 := cornerPower qLo qHi (4231993/4194304:ℚ) (10142794733832,10142794733836) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (3894471/4194304:ℚ) (8890907476342,8890907476352) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (4156615/4194304:ℚ) (9857953880525,9857953880529) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw640,pw0,![pw677,pw678,pw679,pw678]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt174 pt175 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def pw680 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw680,pw681,pw681,pw681]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt177 pt176 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(283191787/1000000000:ℚ), (90409671/250000000:ℚ), (355169529/1000000000:ℚ)], ![(70538159/250000000:ℚ), (70261097/200000000:ℚ), (366541879/1000000000:ℚ)], ![(7963023/31250000:ℚ), (68750313/200000000:ℚ), (401431699/1000000000:ℚ)], ![(8468199/25000000:ℚ), (331186827/1000000000:ℚ), (330085213/1000000000:ℚ)], ![(333703469/1000000000:ℚ), (66651893/200000000:ℚ), (166518533/500000000:ℚ)], ![(9970243/31250000:ℚ), (159139833/500000000:ℚ), (181336279/500000000:ℚ)], ![(269297201/1000000000:ℚ), (318309173/1000000000:ℚ), (206196813/500000000:ℚ)], ![(8636927/40000000:ℚ), (391278767/1000000000:ℚ), (196399029/500000000:ℚ)], ![(13486489/62500000:ℚ), (186153871/500000000:ℚ), (205954217/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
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

end HlawkaCompactBox010Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(283191787/1000000000:ℚ), (90409671/250000000:ℚ), (355169529/1000000000:ℚ)], ![(70538159/250000000:ℚ), (70261097/200000000:ℚ), (366541879/1000000000:ℚ)], ![(7963023/31250000:ℚ), (68750313/200000000:ℚ), (401431699/1000000000:ℚ)], ![(8468199/25000000:ℚ), (331186827/1000000000:ℚ), (330085213/1000000000:ℚ)], ![(333703469/1000000000:ℚ), (66651893/200000000:ℚ), (166518533/500000000:ℚ)], ![(9970243/31250000:ℚ), (159139833/500000000:ℚ), (181336279/500000000:ℚ)], ![(269297201/1000000000:ℚ), (318309173/1000000000:ℚ), (206196813/500000000:ℚ)], ![(8636927/40000000:ℚ), (391278767/1000000000:ℚ), (196399029/500000000:ℚ)], ![(13486489/62500000:ℚ), (186153871/500000000:ℚ), (205954217/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaCompactBox010Chart0.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox010Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

