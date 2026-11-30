-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:43:56.046637+00:00
-- url     : https://prove2.me/submissions/c66cf6e4-1395-479c-b61c-700e727ab79c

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

theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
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

structure RayProfile where
  weights : Fin 4 → ℚ
  coefficients : Fin 3 → ℚ

def RayProfile.signed (p : RayProfile) : Fin (4+3) → ℚ :=
  Fin.addCases p.weights (fun j => -p.coefficients j)

structure RayTrial where
  center : ℚ
  horizontal : ℚ
  vertical : ℚ

def rayMeasurements {R : Type*} [Field R] (x : Fin 3 → R) (h : R) : Fin (4+3) → R :=
  Fin.addCases (fun i => (signCenters (x 0) (x 1) (x 2) i-h)/2) x

private def horizontalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,1,0],![1,0,0],![1,0,0]] main
private def verticalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,0,1],![0,0,1],![0,1,0]] main

def RayTrial.midpoints (t : RayTrial) (r : RayRectangle) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (rayPoint main r.horizontal.midpoint r.vertical.midpoint) t.center
def RayTrial.first (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (horizontalRay main) t.horizontal
def RayTrial.second (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (verticalRay main) t.vertical

def RayTrial.translation (t : RayTrial) (r : RayRectangle) (x y : ℝ) : ℝ :=
  (t.center:ℝ)+(t.horizontal:ℝ)*(x-r.horizontal.midpoint)+
    (t.vertical:ℝ)*(y-r.vertical.midpoint)

private theorem measurements_affine (t : RayTrial) (r : RayRectangle) (main : Fin 3) (x y : ℝ)
    (i : Fin (4+3)) :
    rayMeasurements (rayPoint main x y) (t.translation r x y) i =
      (t.midpoints r main i:ℝ)+(t.first main i:ℝ)*(x-r.horizontal.midpoint)+
        (t.second main i:ℝ)*(y-r.vertical.midpoint) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_left,RayTrial.translation]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,signCenters,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_right]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,
      Matrix.cons_val_two]

structure RayLeaf where
  trial : RayTrial
  powers : Fin (4+3) → PowerRowCertificate

def RayLeaf.Valid (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Prop :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (∀ i,(leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Decidable (leaf.Valid r main lo hi profiles) := by
  unfold RayLeaf.Valid
  infer_instance

def RayLeaf.check (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Bool :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (List.finRange (4+3)).all (fun i =>
    decide ((leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)) &&
    profiles.all (fun p => decide (affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0))

private theorem RayLeaf.valid_of_check {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : leaf.check r main lo hi profiles=true) :
    leaf.Valid r main lo hi profiles := by
  simp only [RayLeaf.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i => H.1 i (List.mem_finRange i),List.forall_iff_forall_mem.mpr H.2⟩

private theorem RayLeaf.sound {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3}
    {lo hi : ℚ} {profiles : List RayProfile} {q x y : ℝ}
    (H : leaf.Valid r main lo hi profiles) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (leaf.trial.translation r x y)) := by
  rw [List.forall_iff_forall_mem] at ⊢
  intro p hp
  obtain ⟨valid,check⟩ := H
  have bound := (List.forall_iff_forall_mem.mp check) p hp
  have Hr := affinePowerSum_nonpos_of_certificate p.signed (leaf.trial.midpoints r main)
    (leaf.trial.first main) (leaf.trial.second main) leaf.powers hlo hl hh valid bound
    (RatInterval.centered hx) (RatInterval.centered hy)
  unfold affinePowerSum at Hr
  simp_rw [←measurements_affine] at Hr
  rw [Fin.sum_univ_add] at Hr
  simp only [RayProfile.signed,rayMeasurements,Fin.addCases_left,Fin.addCases_right,
    Rat.cast_neg,neg_mul,Finset.sum_neg_distrib] at Hr
  exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using Hr)

inductive RayTree where
  | leaf (data : RayLeaf)
  | split (axis : Bool) (lower upper : RayTree)

def RayTree.Valid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Prop
  | .leaf data => data.Valid r main lo hi profiles
  | .split axis lower upper =>
    lower.Valid (r.half axis false) main lo hi profiles ∧ upper.Valid (r.half axis true) main lo hi profiles

instance RayTree.validDecidable (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) (tree : RayTree) :
    Decidable (tree.Valid r main lo hi profiles) :=
  match tree with
  | .leaf data => inferInstanceAs (Decidable (data.Valid r main lo hi profiles))
  | .split axis lower upper =>
    @instDecidableAnd _ _ (RayTree.validDecidable (r.half axis false) main lo hi profiles lower)
      (RayTree.validDecidable (r.half axis true) main lo hi profiles upper)

def RayTree.check (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Bool
  | .leaf data => data.check r main lo hi profiles
  | .split axis lower upper =>
    lower.check (r.half axis false) main lo hi profiles && upper.check (r.half axis true) main lo hi profiles

theorem RayTree.valid_of_check {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : tree.check r main lo hi profiles=true) :
    tree.Valid r main lo hi profiles := by
  induction tree generalizing r with
  | leaf data => exact RayLeaf.valid_of_check H
  | split axis lower upper left right =>
    rw [RayTree.check,Bool.and_eq_true] at H
    exact ⟨left H.1,right H.2⟩

theorem RayTree.sound {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} (H : tree.Valid r main lo hi profiles)
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) h) := by
  induction tree generalizing r with
  | leaf data => exact ⟨_,RayLeaf.sound H hlo hl hh hx hy⟩
  | split axis lower upper left right =>
    obtain ⟨side,hs,ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 hs ht
    · exact right H.2 hs ht

theorem RayTree.critical_root {tree : RayTree} {main : Fin 3}
    {profiles : List RayProfile} {x y : ℝ}
    (H : tree.Valid RayRectangle.root main (39624/25000) (396241/250000) profiles)
    (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, profiles.Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) :=
  RayTree.sound H (by norm_num) criticalQ_rational_bounds.1 criticalQ_rational_bounds.2
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hx))
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hy))

theorem scalarBudget_of_profile_mix {n : ℕ} {q cap : ℝ} (hq : 0<q)
    (p : Fin n → RayProfile) (μ : Fin n → ℝ) (hμ : ∀ i,0≤μ i)
    (hSum : ∑ i,μ i=1)
    (ha : ∀ i j,0≤(p i).coefficients j)
    (hs : ∀ i,∑ j,((p i).coefficients j:ℝ)≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h,(List.ofFn p).Forall (fun profile =>
        RayBudget q (fun i => (profile.weights i:ℝ)) (fun j => (profile.coefficients j:ℝ))
          (rayPoint main x y) h)) :
    ScalarBudget q (fun j => ∑ i,μ i*((p i).weights j:ℝ)) cap := by
  let a := fun (j : Fin 3) => ∑ i,μ i*((p i).coefficients j:ℝ)
  apply scalarBudget_of_charts (a:=a) hq
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by exact_mod_cast ha i j)
  · unfold a
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i,μ i*cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hμ i)
      _ = cap := by rw [← Finset.sum_mul,hSum,one_mul]
  · intro main x y hx hy
    obtain ⟨h,H⟩ := charts main x y hx hy
    refine ⟨h,?_⟩
    have ht (i : Fin n) := (List.forall_iff_forall_mem.mp H) (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold RayBudget a at *
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun j i =>
      μ i*((p i).coefficients j:ℝ)*moment q (rayPoint main x y j))]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hμ i)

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

structure PackedPowerRow where
  center : ℕ × ℕ
  left : ℕ × ℕ
  right : ℕ × ℕ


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerBilinear where
  affine : CornerChart
  mixed : ℚ

def CornerBilinear.at (f : CornerBilinear) (x y : ℚ) : CornerChart :=
  ⟨fun i => f.affine.offsets i+f.mixed*x*y, f.affine.horizontal, f.affine.vertical⟩

noncomputable def CornerBilinear.residual (f : CornerBilinear) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ)*moment q ((f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+
    (f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y))-
    ((p.constant:ℝ)+(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y)

theorem CornerBilinear.residual_at (f : CornerBilinear) (p : CornerProfile) (q : ℝ) (x y : ℚ) :
    (f.at x y).residual p q (x:ℝ) (y:ℝ) = f.residual p q x y := by
  unfold CornerChart.residual CornerBilinear.residual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [CornerBilinear.at]
  push_cast
  congr 2 <;> ring

def segmentMinAbs (u v : ℚ) : ℚ :=
  if 0≤u ∧ 0≤v then min u v else if u≤0 ∧ v≤0 then min (-u) (-v) else 0

theorem segmentMinAbs_nonneg (u v : ℚ) : 0≤segmentMinAbs u v := by
  unfold segmentMinAbs
  split
  · rename_i h
    exact le_min h.1 h.2
  · split
    · rename_i h
      exact le_min (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2)
    · exact le_rfl

theorem segmentMinAbs_le {a b u v : ℚ} {z : ℝ} (ha : (a:ℝ)≤z) (hb : z≤(b:ℝ)) :
    (segmentMinAbs (u+v*a) (u+v*b):ℝ) ≤ |(u:ℝ)+(v:ℝ)*z| := by
  obtain ⟨θ,hθ,hθ',hZ⟩ := exists_blend ha hb
  have hP : 0≤1-θ := sub_nonneg.mpr hθ'
  have E : (u:ℝ)+(v:ℝ)*z = θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b) := by rw [hZ]; ring
  rw [E]
  unfold segmentMinAbs
  split
  · rename_i h
    push_cast
    refine le_trans ?_ (le_abs_self _)
    have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hθ)
      (mul_le_mul_of_nonneg_left (min_le_right ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hP)
    nlinarith only [H]
  · split
    · push_cast
      refine le_trans ?_ (neg_le_abs _)
      have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hθ)
        (mul_le_mul_of_nonneg_left (min_le_right (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hP)
      nlinarith only [H]
    · exact_mod_cast abs_nonneg (θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b))

def CornerBilinear.radiiValid {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) : Prop :=
  let inside := fun (x y : ℚ) i =>
    |(f.at x y).offsets i+f.affine.horizontal i*x+f.affine.vertical i*y| ≤ 1/(rad i).base
  ∀ i, 0 < (rad i).base ∧ inside r.horizontal.lo r.vertical.lo i ∧
    inside r.horizontal.lo r.vertical.hi i ∧ inside r.horizontal.hi r.vertical.lo i ∧ inside r.horizontal.hi r.vertical.hi i

instance {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle) (rad : Fin 4 → CubePower (2-hi) (2-lo)) :
    Decidable (f.radiiValid r rad) := by
  unfold CornerBilinear.radiiValid
  infer_instance

theorem CornerBilinear.radiiValid_sound {lo hi : ℚ} {f : CornerBilinear} {r : RayRectangle}
    {rad : Fin 4 → CubePower (2-hi) (2-lo)} (H : f.radiiValid r rad) (i : Fin 4) {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+(f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y| ≤ 1/(rad i).base := by
  obtain ⟨_,h00,h01,h10,h11⟩ := H i
  simp only [CornerBilinear.at] at h00 h01 h10 h11
  have rearrange (a b : ℚ) (h : |f.affine.offsets i+f.mixed*a*b+f.affine.horizontal i*a+
      f.affine.vertical i*b| ≤ 1/(rad i).base) :
      |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b| ≤ 1/(rad i).base := by
    rw [show (f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b =
      (f.affine.offsets i:ℝ)+(f.mixed:ℝ)*a*b+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b by ring]
    exact_mod_cast h
  exact abs_biaffine_rectangle_le (rearrange _ _ h00) (rearrange _ _ h01)
    (rearrange _ _ h10) (rearrange _ _ h11) hx.1 hx.2 hy.1 hy.2

def CornerBilinear.horizontalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.horizontal i+f.mixed*r.vertical.lo) (f.affine.horizontal i+f.mixed*r.vertical.hi)

def CornerBilinear.verticalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.vertical i+f.mixed*r.horizontal.lo) (f.affine.vertical i+f.mixed*r.horizontal.hi)

theorem cornerBlendLower_of_abs {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q t : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (ht : |(s:ℝ)|≤|t|) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*(t*(b-a))^2 := by
  refine (cornerBlendLower_sound p hbase hlo hhi hl hh).trans ?_
  have h : 1 ≤ q := (show (1:ℝ) ≤ lo by exact_mod_cast hlo).trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ht) (sq_nonneg _)

def CornerBilinear.margin {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem CornerBilinear.check {lo hi : ℚ} {q : ℝ} {f : CornerBilinear} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches (f.at r.horizontal.lo r.vertical.lo) r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches (f.at r.horizontal.lo r.vertical.hi) r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches (f.at r.horizontal.hi r.vertical.lo) r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches (f.at r.horizontal.hi r.vertical.hi) r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : f.radiiValid r rad)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => f.margin r c00 c01 c10 c11 rad gx gy p ≤ 0))
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ps.Forall (fun p => f.residual p q x y ≤ 0) := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hrX (i : Fin 4) (v : ℝ) (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.horizontalMin r i:ℝ)| ≤ |(f.affine.horizontal i:ℝ)+(f.mixed:ℝ)*v| := by
    unfold CornerBilinear.horizontalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hv₀ hv₁
  have hrY (i : Fin 4) (u : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ)) :
      |(f.verticalMin r i:ℝ)| ≤ |(f.affine.vertical i:ℝ)+(f.mixed:ℝ)*u| := by
    unfold CornerBilinear.verticalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hu₀ hu₁
  have H := biaffineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.affine.offsets i:ℝ))
    (fun i => (f.affine.horizontal i:ℝ)) (fun i => (f.affine.vertical i:ℝ)) (fun _ => (f.mixed:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad (fun i _ _ ha hb hc hd => CornerBilinear.radiiValid_sound hr i ⟨ha,hb⟩ ⟨hc,hd⟩)
    (fun i v ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrX i v ha hb))
    (fun i u ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrY i u ha hb))
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (by simpa only [f.residual_at,CornerBilinear.residual] using c00.sound _ _ m00 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c01.sound _ _ m01 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c10.sound _ _ m10 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c11.sound _ _ m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)

def cornerBilinearOf (main : Fin 3) (shift : Fin 3 → ℚ) (cross : ℚ) : CornerBilinear :=
  ⟨cornerChartOf main shift,-cross/2⟩

theorem rayBudget_of_bilinear_corner {main : Fin 3} {shift : Fin 3 → ℚ} {cross : ℚ}
    {w : Fin 4 → ℚ} {a : Fin 3 → ℚ} {q x y : ℝ}
    (h : (cornerBilinearOf main shift cross).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y)
      (cornerShift main shift x y+(cross:ℝ)*x*y) := by
  let f := cornerChartOf main shift
  have hx (i : Fin 4) : (f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+((-cross/2:ℚ):ℝ)*x*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i-
        (cornerShift main shift x y+(cross:ℝ)*x*y))/2 := by
    fin_cases main <;> fin_cases i <;> simp [f,cornerChartOf,cornerShift,chartHorizontal,chartVertical,
      signCenters,rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ,chartHorizontal,chartVertical,rayPoint,moment,
      Matrix.cons_val_two] <;> ring
  change (∑ i,(w i:ℝ)*moment q ((f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+
    ((-cross/2:ℚ):ℝ)*x*y))-((a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y) ≤ 0 at h
  simp_rw [hx] at h
  rw [hy] at h
  exact sub_nonpos.mp h

def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

theorem adaptiveCornerCheck_of_bilinear {main : Fin 3} {profiles : List RayProfile}
    {q : ℝ} {r : RayRectangle} {shift : Fin 3 → ℚ} {cross : ℚ}
    (valid : ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
      (profiles.map (fun p => cornerProfileOf main p.weights p.coefficients)).Forall
        (fun p => (cornerBilinearOf main shift cross).residual p q x y ≤ 0)) :
    AdaptiveCornerCheck main profiles q r := by
  intro x y hx hy
  refine ⟨cornerShift main shift x y+(cross:ℝ)*x*y,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hmem
  have hm : cornerProfileOf main p.weights p.coefficients ∈
      profiles.map (fun p => cornerProfileOf main p.weights p.coefficients) := List.mem_map_of_mem hmem
  have h := List.forall_iff_forall_mem.mp (valid x y hx hy) _ hm
  exact rayBudget_of_bilinear_corner h

theorem adaptiveCornerCheck_split {main : Fin 3} {profiles : List RayProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : AdaptiveCornerCheck main profiles q (rect.half axis false))
    (h1 : AdaptiveCornerCheck main profiles q (rect.half axis true)) :
    AdaptiveCornerCheck main profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RayProfile.omittedBeta (p : RayProfile) (j : Fin 3) : ℚ :=
  (p.coefficients j-p.weights (![2,1,0] j))/p.weights 3

def RayProfile.OmittedCoherent (p : RayProfile) : Prop :=
  0 ≤ p.weights 3 ∧ ∀ j,
    p.coefficients j = p.weights (![2,1,0] j)+p.weights 3*p.omittedBeta j

instance (p : RayProfile) : Decidable p.OmittedCoherent := by
  unfold RayProfile.OmittedCoherent
  infer_instance

def omittedCornerArgs {R : Type*} [Sub R] (x : Fin 3 → R) : Fin 4 → R :=
  ![x 0,x 1,x 2,x 2-x 0-x 1]

def omittedCornerCenter (r : RayRectangle) (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (rayPoint main ((r.horizontal.lo+r.horizontal.hi)/2) ((r.vertical.lo+r.vertical.hi)/2))

def omittedCornerX (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,1,0],![1,0,0],![1,0,0]] main)

def omittedCornerY (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,0,1],![0,0,1],![0,1,0]] main)

def RayProfile.omittedWeights (p : RayProfile) : Fin 4 → ℚ :=
  ![-p.omittedBeta 0,-p.omittedBeta 1,-p.omittedBeta 2,1]

def omittedCornerPowerRows (r : RayRectangle) (main : Fin 3)
    (data : Fin 4 → PackedPowerRow) (i : Fin 4) : PowerRowCertificate :=
  let c := omittedCornerCenter r main i
  let range := affineArgumentInterval c (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius
  ⟨powerIntervalFromScaled |c| (data i).center,
    powerIntervalFromScaled |range.lo| (data i).left,
    powerIntervalFromScaled |range.hi| (data i).right⟩

def OmittedCornerValid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (data : Fin 4 → PackedPowerRow) (profiles : List RayProfile) : Prop :=
  let c := omittedCornerCenter r main
  let u := omittedCornerX main
  let v := omittedCornerY main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  let powers := omittedCornerPowerRows r main data
  (∀ i,(powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => p.weights 3 = 0 ∨
      affinePowerBound p.omittedWeights u v (fun i => (powers i).center.values)
        (fun i => (powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (data : Fin 4 → PackedPowerRow)
    (profiles : List RayProfile) : Decidable (OmittedCornerValid r main lo hi data profiles) := by
  unfold OmittedCornerValid
  infer_instance

theorem omittedCornerArgs_affine (r : RayRectangle) (main : Fin 3) (x y : ℝ) (i : Fin 4) :
    omittedCornerArgs (rayPoint main x y) i =
      (omittedCornerCenter r main i:ℝ)+(omittedCornerX main i:ℝ)*
        (x-((r.horizontal.lo+r.horizontal.hi)/2:ℚ))+(omittedCornerY main i:ℝ)*
        (y-((r.vertical.lo+r.vertical.hi)/2:ℚ)) := by
  fin_cases main <;> fin_cases i <;> simp [omittedCornerCenter,omittedCornerX,omittedCornerY,
    omittedCornerArgs, rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem omittedCorner_budget {q : ℝ} {p : RayProfile} (hp : p.OmittedCoherent)
    (x : Fin 3 → ℝ) (h : p.weights 3 = 0 ∨
      moment q (x 2-x 0-x 1) - (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)) ≤ 0) :
    RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      x (x 0+x 1-x 2) := by
  have hRow (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2))/2 =
      (![x 2,-x 1,-x 0,x 2-x 0-x 1] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hCoeffs (j : Fin 3) : (p.coefficients j:ℝ) =
      (p.weights (![2,1,0] j):ℝ)+(p.weights 3:ℝ)*(p.omittedBeta j:ℝ) := by
    exact_mod_cast hp.2 j
  have hE : (p.weights 3:ℝ)*(moment q (x 2-x 0-x 1)-
      (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)))≤0 := by
    rcases h with h₀ | h₁
    · simp [h₀]
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.1) h₁
  unfold RayBudget
  simp_rw [hRow,hCoeffs]
  rw [Fin.sum_univ_four,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hE
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,moment_even] at ⊢
  nlinarith only [hE]

theorem omittedCorner_centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-((r.lo+r.hi)/2:ℚ)| ≤ (r.radius:ℝ) := by
  unfold RatInterval.radius
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem adaptiveCornerCheck_omitted {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {lo hi : ℚ} {q : ℝ} (data : Fin 4 → PackedPowerRow) (hlo : 1<lo)
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hm : ps.Forall RayProfile.OmittedCoherent)
    (H : OmittedCornerValid r main lo hi data ps) : AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let R := rayPoint main x y
  refine ⟨R 0+R 1-R 2,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  obtain ⟨valid,check⟩ := H
  rcases List.forall_iff_forall_mem.mp check p hp with h₀ | h₁
  · exact Or.inl h₀
  · right
    have HB := affinePowerSum_nonpos_of_certificate p.omittedWeights (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (omittedCornerPowerRows r main data)
      hlo hl hh valid h₁ (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at HB
    simp_rw [← omittedCornerArgs_affine] at HB
    rw [Fin.sum_univ_four] at HB
    rw [Fin.sum_univ_three]
    simp only [RayProfile.omittedWeights,omittedCornerArgs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Rat.cast_neg,Rat.cast_one,one_mul] at HB
    linarith only [HB]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

private theorem rpow_three_halves_le_of_cube_le_sq {z bound : ℝ}
    (hz : 0 ≤ z) (hbound : 0 ≤ bound) (h : z ^ 3 ≤ bound ^ 2) :
    z ^ (3 / 2 : ℝ) ≤ bound := by
  have hpow : (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = z ^ (3 : ℕ) := by
    calc
      (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
          (z ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = z ^ (3 : ℝ) := by rw [← Real.rpow_mul hz]; norm_num
      _ = z ^ (3 : ℕ) := Real.rpow_natCast z 3
  exact (sq_le_sq₀ (Real.rpow_nonneg hz _) hbound).mp (hpow.symm ▸ h)

theorem moment_omitted_residual_nonpos_of_power_bounds {q cap budget : ℝ}
    (x beta lower upper : Fin 3 → ℝ)
    (hq : 3 / 2 ≤ q) (hq' : q ≤ 2)
    (hunit : ∀ j, |x j| ≤ 1) (hnonneg : ∀ j, 0 ≤ lower j)
    (hlower : ∀ j, lower j ≤ |x j|) (hupper : ∀ j, |x j| ≤ upper j)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))
    (hbound : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw (by linarith only [hq])).trans
    rcases hcap with ⟨hunit', hcube⟩ | ⟨hone, hsquare⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hunit' (by norm_num) hq).trans
        (rpow_three_halves_le_of_cube_le_sq hcap₀ hbudget hcube)
    · exact (Real.rpow_le_rpow_of_exponent_le hone hq').trans
        (by simpa only [Real.rpow_two] using hsquare)
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      unfold moment
      have hl := (sq_le_sq₀ (hnonneg j) (abs_nonneg _)).mpr (hlower j)
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by linarith only [hq]) hq'
      exact hl.trans (by simpa only [Real.rpow_two] using hr)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      unfold moment
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hq] : (1 : ℝ) ≤ q)
      exact (by simpa only [Real.rpow_one] using hr : |x j| ^ q ≤ |x j|).trans (hupper j)
  exact sub_nonpos.mpr (hmoment.trans (hbound.trans hsum))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def monotoneRayBounds (r : RayRectangle) (main : Fin 3) : Fin 3 → RatInterval :=
  let unit : RatInterval := ⟨1, 1⟩
  ![![unit, r.horizontal, r.vertical], ![r.horizontal, unit, r.vertical],
    ![r.horizontal, r.vertical, unit]] main

private def minimumMagnitude (r : RatInterval) : ℚ := max 0 (max r.lo (-r.hi))

private def maximumMagnitude (r : RatInterval) : ℚ := max (-r.lo) r.hi

private theorem magnitude_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    0 ≤ (minimumMagnitude r : ℝ) ∧ (minimumMagnitude r : ℝ) ≤ |x| ∧
      |x| ≤ (maximumMagnitude r : ℝ) := by
  unfold minimumMagnitude maximumMagnitude
  push_cast
  refine ⟨le_max_left _ _, max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
    ((neg_le_neg hx.2).trans (neg_le_abs _))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hx.1, le_max_left (-(r.lo : ℝ)) (r.hi : ℝ)]
  · exact hx.2.trans (le_max_right _ _)

private def omittedRayBounds (r : Fin 3 → RatInterval) : RatInterval :=
  ⟨(r 2).lo - (r 0).hi - (r 1).hi, (r 2).hi - (r 0).lo - (r 1).lo⟩

private def monotoneBudget (p : RayProfile) (r : Fin 3 → RatInterval) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * minimumMagnitude (r j) ^ 2
    else p.omittedBeta j * maximumMagnitude (r j)

def OmittedMonotoneValid (r : RayRectangle) (main : Fin 3) (p : RayProfile) : Prop :=
  let ranges := monotoneRayBounds r main
  let cap := maximumMagnitude (omittedRayBounds ranges)
  let budget := monotoneBudget p ranges
  (∀ j, maximumMagnitude (ranges j) ≤ 1) ∧ 0 ≤ budget ∧
    ((cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))

instance (r : RayRectangle) (main : Fin 3) (p : RayProfile) :
    Decidable (OmittedMonotoneValid r main p) := by
  unfold OmittedMonotoneValid
  infer_instance

theorem omitted_residual_nonpos_of_monotone_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} (hq : 3 / 2 ≤ q) (hq' : q ≤ 2) (valid : OmittedMonotoneValid r main p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (monotoneBudget p ranges : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then
        (p.omittedBeta j : ℝ) * (minimumMagnitude (ranges j) : ℝ) ^ 2
      else (p.omittedBeta j : ℝ) * (maximumMagnitude (ranges j) : ℝ) := by
    unfold monotoneBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_power_bounds z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    hq hq'
    (fun j => (magnitude_contains (hcontains j)).2.2.trans (by exact_mod_cast valid.1 j))
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.2.1)
    (by exact_mod_cast valid.2.2) hbudget.le


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem rpow_ratio_pow {z : ℝ} {m n : ℕ} (hz : 0 ≤ z) (hn : n ≠ 0) :
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n = z ^ m := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n =
        (z ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = z ^ (m : ℝ) := by rw [← Real.rpow_mul hz, div_mul_cancel₀ _ hcast]
    _ = z ^ m := Real.rpow_natCast z m

theorem rpow_ratio_le_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    z ^ ((m : ℝ) / (n : ℝ)) ≤ bound ↔ z ^ m ≤ bound ^ n := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hz _) hb hn, rpow_ratio_pow hz hn]

theorem le_rpow_ratio_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    bound ≤ z ^ ((m : ℝ) / (n : ℝ)) ↔ bound ^ n ≤ z ^ m := by
  rw [← pow_le_pow_iff_left₀ hb (Real.rpow_nonneg hz _) hn, rpow_ratio_pow hz hn]

theorem moment_omitted_residual_nonpos_of_rational_powers {q cap budget : ℝ}
    (x beta lo hi lower upper : Fin 3 → ℝ)
    (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, hi j ≤ 1)
    (hLower : ∀ j, lo j ≤ |x j|) (hUpper : ∀ j, |x j| ≤ hi j)
    (hLowerPower : ∀ j, 0 ≤ lower j ∧ lower j ^ 5 ≤ lo j ^ 8)
    (hUpperPower : ∀ j, 0 ≤ upper j ∧ hi j ^ 19 ≤ upper j ^ 12)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))
    (hbudgetLower : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw hq₀).trans
    rcases hcap with ⟨hcap₁, hproof⟩ | ⟨hcap₁, hproof⟩
    · have hratio : cap ^ (19 / 12 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hcap₁ (by norm_num) hq).trans hratio
    · have hratio : cap ^ (8 / 5 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=8) (n:=5) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_le hcap₁ hq').trans hratio
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      have hratio : lower j ≤ lo j ^ (8 / 5 : ℝ) := by
        exact (le_rpow_ratio_iff (m:=8) (n:=5) (hlo j) (hLowerPower j).1 (by decide)).mpr
          (hLowerPower j).2
      have hbase := Real.rpow_le_rpow (hlo j) (hLower j) (by norm_num : 0 ≤ (8 / 5 : ℝ))
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) hq₀ hq'
      exact hratio.trans (hbase.trans hexponent)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      have hratio : hi j ^ (19 / 12 : ℝ) ≤ upper j := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) ((abs_nonneg _).trans (hUpper j))
          (hUpperPower j).1 (by decide)).mpr (hUpperPower j).2
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) (by norm_num) hq
      have hbase := Real.rpow_le_rpow (abs_nonneg (x j)) (hUpper j)
        (by norm_num : 0 ≤ (19 / 12 : ℝ))
      exact hexponent.trans (hbase.trans hratio)
  exact sub_nonpos.mpr (hmoment.trans (hbudgetLower.trans hsum))


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

private def rationalRayPowerBounds (r : RayRectangle) (main : Fin 3)
    (lower upper : Fin 3 → ℚ) : Prop :=
  let ranges := monotoneRayBounds r main
  ∀ j, maximumMagnitude (ranges j) ≤ 1 ∧
    (0 ≤ lower j ∧ lower j ^ 5 ≤ minimumMagnitude (ranges j) ^ 8) ∧
    (0 ≤ upper j ∧ maximumMagnitude (ranges j) ^ 19 ≤ upper j ^ 12)

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) :
    Decidable (rationalRayPowerBounds r main lower upper) := by
  unfold rationalRayPowerBounds
  infer_instance

private def rationalRayBudget (p : RayProfile) (lower upper : Fin 3 → ℚ) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * lower j else p.omittedBeta j * upper j

private def rationalOmittedValid (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ)
    (p : RayProfile) : Prop :=
  let cap := maximumMagnitude (omittedRayBounds (monotoneRayBounds r main))
  let budget := rationalRayBudget p lower upper
  0 ≤ budget ∧ ((cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) (p : RayProfile) :
    Decidable (rationalOmittedValid r main lower upper p) := by
  unfold rationalOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_rational_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {lower upper : Fin 3 → ℚ} (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (powers : rationalRayPowerBounds r main lower upper)
    (valid : rationalOmittedValid r main lower upper p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (rationalRayBudget p lower upper : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then (p.omittedBeta j : ℝ) * (lower j : ℝ)
        else (p.omittedBeta j : ℝ) * (upper j : ℝ) := by
    unfold rationalRayBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_rational_powers z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    (fun j => lower j) (fun j => upper j) hq hq'
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => by exact_mod_cast (powers j).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (fun j => by exact_mod_cast (powers j).2.1)
    (fun j => by exact_mod_cast (powers j).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.1)
    (by exact_mod_cast valid.2) hbudget.le

theorem adaptiveCornerCheck_omitted_rational {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)

end HlawkaSchatten.Threshold






open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaLowerHigh4RationalMonotoneChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (12778123/33554432:ℚ) (2164972785432,2164972785458) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20776309/33554432:ℚ) (4677783695625,4677783695652) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (46332555/33554432:ℚ) (16676729058549,16676729058609) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3649069/16777216:ℚ) (891050666281,891050666299) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4739539/16777216:ℚ) (1348594151609,1348594151630) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (28814893/16777216:ℚ) (23566935829173,23566935829312) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5481915/8388608:ℚ) (5095257390066,5095257390092) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2906693/8388608:ℚ) (1864045224435,1864045224459) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1287611/8388608:ℚ) (512850453459,512850453472) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (9676219/8388608:ℚ) (12539860342652,12539860342674) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-760929/8388608:ℚ), (80575/4194304:ℚ), (-14299981/16777216:ℚ)]

private def mixed_000 : ℚ := (-912697/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (4096087/8388608:ℚ) (3210467816038,3210467816066) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (98217/8388608:ℚ) (8682400228,8682400232) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (12484695/8388608:ℚ) (18780366469935,18780366470018) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (3737331/8388608:ℚ) (2776353441622,2776353441649) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4651277/8388608:ℚ) (3927019481164,3927019481192) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (12125939/8388608:ℚ) (17932233414369,17932233414442) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (11509391/16777216:ℚ) (5502918338076,5502918338101) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3120783/16777216:ℚ) (695431114109,695431114124) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5267825/16777216:ℚ) (1594496252112,1594496252135) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (19897999/16777216:ℚ) (13104760645378,13104760645405) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(1385463/4194304:ℚ), (159575/4194304:ℚ), (-894439/1048576:ℚ)]

private def mixed_0010 : ℚ := (63547/262144:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw35 := cornerPower qLo qHi (9685783/16777216:ℚ) (4186503576196,4186503576224) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1297175/16777216:ℚ) (172967053500,172967053507) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (2897129/16777216:ℚ) (618111158111,618111158126) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (22268695/16777216:ℚ) (15664284389275,15664284389325) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (26937507/33554432:ℚ) (7060028895292,7060028895312) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (6616925/33554432:ℚ) (762874254470,762874254487) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (1771683/33554432:ℚ) (94498771035,94498771041) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (35326115/33554432:ℚ) (10849695534101,10849695534110) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-815543/4194304:ℚ), (-599981/4194304:ℚ), (-7585069/8388608:ℚ)]

private def mixed_00110 : ℚ := (-2022629/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw49 := cornerPower qLo qHi (24629829/33554432:ℚ) (6125728877663,6125728877686) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (535995/33554432:ℚ) (14206057329,14206057333) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (41407045/33554432:ℚ) (13955508479633,13955508479668) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw49,pw50,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (3431231/4194304:ℚ) (7274036957704,7274036957722) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (285503/4194304:ℚ) (141341838559,141341838566) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (763073/4194304:ℚ) (671396467943,671396467958) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4479807/4194304:ℚ) (11100153272628,11100153272639) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1100741/2097152:ℚ), (-118381/2097152:ℚ), (-7551849/8388608:ℚ)]

private def mixed_001110 : ℚ := (827197/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw47,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw59 := cornerPower qLo qHi (25841745/33554432:ℚ) (6610294163638,6610294163659) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (675921/33554432:ℚ) (20518002547,20518002551) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3518383/33554432:ℚ) (280334781083,280334781092) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (38424657/33554432:ℚ) (12396271049734,12396271049755) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (1858615/2097152:ℚ) (8258170016390,8258170016403) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (238537/2097152:ℚ) (318917143037,318917143048) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (23607/2097152:ℚ) (8157542272,8157542276) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (2120759/2097152:ℚ) (10179000886719,10179000886724) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-703181/2097152:ℚ), (-40319/131072:ℚ), (-15760957/16777216:ℚ)]

private def mixed_0011110 : ℚ := (-1588417/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw70,pw68,pw71] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw72 := cornerPower qLo qHi (28755623/33554432:ℚ) (7830050146265,7830050146281) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (604505/33554432:ℚ) (17189793951,17189793955) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (37144231/33554432:ℚ) (11747963551509,11747963551524) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw72,pw73,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (29941745/33554432:ℚ) (8348097105668,8348097105682) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (581617/33554432:ℚ) (16169710819,16169710823) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (3612687/33554432:ℚ) (292337010288,292337010298) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (34136049/33554432:ℚ) (10276119555757,10276119555762) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw75,pw76,pw77,pw78]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(1333011/2097152:ℚ), (-394745/2097152:ℚ), (-7828213/8388608:ℚ)]

private def mixed_00111110 : ℚ := (421981/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw79,pw47,pw80] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw81 := cornerPower qLo qHi (7344983/8388608:ℚ) (8101194920686,8101194920700) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (4951/8388608:ℚ) (76236135,76236138) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (519337/8388608:ℚ) (121614091840,121614091846) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (8917847/8388608:ℚ) (11018250421548,11018250421558) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (31447677/33554432:ℚ) (9023299270231,9023299270240) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2106755/33554432:ℚ) (124353995530,124353995537) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (9603/33554432:ℚ) (24206625,24206628) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (33544829/33554432:ℚ) (9995464348550,9995464348553) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw67,pw3,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw90.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(-661261/1048576:ℚ), (-1056121/2097152:ℚ), (-8190149/8388608:ℚ)]

private def mixed_001111110 : ℚ := (-135691/16384:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 2 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw68,pw90,pw92] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def pw93 := cornerPower qLo qHi (32883189/33554432:ℚ) (9684794898306,9684794898311) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (671243/33554432:ℚ) (20293388199,20293388203) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw93,pw94,pw94,pw93]⟩

private def gap8Cap : ℚ := 4*(pw89.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw89 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_001111111 : Fin 3 → ℚ := ![(-48367/131072:ℚ), (-211073/524288:ℚ), (-16105973/16777216:ℚ)]

private def mixed_001111111 : ℚ := (-873699/131072:ℚ)

private def form_001111111 : CornerBilinear := cornerBilinearOf 2 shift_001111111 mixed_001111111

private theorem check_001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111) (cross:=mixed_001111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111) (ps:=profiles) box_001111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw79,pw68,pw96] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw97 := cornerPower qLo qHi (19409981/33554432:ℚ) (4199669711605,4199669711633) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (30921667/33554432:ℚ) (8785256526499,8785256526510) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (36187197/33554432:ℚ) (11271839052466,11271839052478) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw97,pw98,pw97,pw99]⟩

private def pw100 := cornerPower qLo qHi (7196363/8388608:ℚ) (7842927634847,7842927634863) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (5386549/8388608:ℚ) (4955483640107,4955483640134) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3002059/8388608:ℚ) (1961903815328,1961903815352) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw100,pw101,pw102,pw100]⟩

private def gap9Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-760929/8388608:ℚ), (652441/4194304:ℚ), (-14299981/16777216:ℚ)]

private def mixed_0100 : ℚ := (-112967/2097152:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt18 pt3 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw91,pw104,pw105] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw106 := cornerPower qLo qHi (13289221/16777216:ℚ) (6911455336816,6911455336837) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (20265211/16777216:ℚ) (13490139161682,13490139161712) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw106,pw107,pw106,pw106]⟩

private def pw108 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (23841909/33554432:ℚ) (5818050858184,5818050858208) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (26489739/33554432:ℚ) (6874931789118,6874931789138) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (15453301/33554432:ℚ) (2926157863172,2926157863199) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (32230517/33554432:ℚ) (9381897923569,9381897923576) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw108,pw7,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (966555/1048576:ℚ) (8788901155470,8788901155481) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1130597/1048576:ℚ) (11267843839296,11267843839308) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (704411/1048576:ℚ) (5323043695380,5323043695405) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw108,pw0,![pw113,pw114,pw115,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw116.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-159117/2097152:ℚ), (1542587/8388608:ℚ), (-1689307/2097152:ℚ)]

private def mixed_01010 : ℚ := (40305/1048576:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw117,pw45,pw96] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw118 := cornerPower qLo qHi (27613603/33554432:ℚ) (7342934797620,7342934797639) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (31106653/33554432:ℚ) (8868703005074,8868703005084) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (19224995/33554432:ℚ) (4136409011300,4136409011328) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw108,pw108,![pw118,pw119,pw120,pw118]⟩

private def pw121 := cornerPower qLo qHi (8018089/8388608:ℚ) (9309033148585,9309033148593) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6661975/8388608:ℚ) (6940104567019,6940104567039) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3823785/8388608:ℚ) (2878832819003,2878832819030) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (5920937/8388608:ℚ) (5756997346550,5756997346574) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw108,![pw121,pw122,pw123,pw124]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_010110 : Fin 3 → ℚ := ![(-1718819/4194304:ℚ), (469245/1048576:ℚ), (-8630337/8388608:ℚ)]

private def mixed_010110 : ℚ := (242395/524288:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt19 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw91,pw104,pw125] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def pw126 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (3728719/4194304:ℚ) (8298660956261,8298660956274) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (3611313/4194304:ℚ) (7888341823379,7888341823394) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (2155855/4194304:ℚ) (3482425807758,3482425807786) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (3204431/4194304:ℚ) (6526850280501,6526850280522) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw126,pw108,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (33137915/33554432:ℚ) (9803971383789,9803971383793) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33970949/33554432:ℚ) (10197457233732,10197457233736) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (20555003/33554432:ℚ) (4599056139301,4599056139328) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw126,pw0,![pw131,pw132,pw133,pw133]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw18.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw116.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101110 : Fin 3 → ℚ := ![(-142979/2097152:ℚ), (926111/4194304:ℚ), (-7164351/8388608:ℚ)]

private def mixed_0101110 : ℚ := (3997/262144:ℚ)

private def form_0101110 : CornerBilinear := cornerBilinearOf 2 shift_0101110 mixed_0101110

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110) (cross:=mixed_0101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110) (ps:=profiles) box_0101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw96,pw31,pw56] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0101111) (main:=2) ![(345901/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw134 := cornerPower qLo qHi (12567325/16777216:ℚ) (6325918345466,6325918345488) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (8404195/16777216:ℚ) (3343155476735,3343155476763) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (4178717/16777216:ℚ) (1104573688417,1104573688436) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16761629/16777216:ℚ) (9985278787284,9985278787287) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (15115797/16777216:ℚ) (8476545135106,8476545135119) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (5855723/16777216:ℚ) (1885607247795,1885607247819) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2532885/16777216:ℚ) (499551513371,499551513384) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw138,pw139,pw140,pw138]⟩

private def gap16Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-815543/4194304:ℚ), (12705/65536:ℚ), (-7585069/8388608:ℚ)]

private def mixed_011000 : ℚ := (-87097/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt27 pt8 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw141,pw44,pw80] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw142 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (27504473/33554432:ℚ) (7296993085439,7296993085458) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (14438567/33554432:ℚ) (2627518857439,2627518857465) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (6532953/33554432:ℚ) (747586897779,747586897795) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (31698777/33554432:ℚ) (9137759453766,9137759453775) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw142,pw15,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (7769863/8388608:ℚ) (8856414484898,8856414484909) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (4813049/8388608:ℚ) (4145688856926,4145688856953) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2526983/8388608:ℚ) (1493123483814,1493123483836) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6721287/8388608:ℚ) (7038291255939,7038291255958) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw142,pw7,![pw147,pw148,pw149,pw150]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw46.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110010 : Fin 3 → ℚ := ![(-174247/1048576:ℚ), (423397/2097152:ℚ), (-113197/131072:ℚ)]

private def mixed_0110010 : ℚ := (75823/524288:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt19 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw17,pw46,pw95] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw151 := cornerPower qLo qHi (14728551/16777216:ℚ) (8134946894824,8134946894838) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8340121/16777216:ℚ) (3302847523628,3302847523655) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (4242791/16777216:ℚ) (1131538153735,1131538153755) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw142,pw142,![pw151,pw152,pw153,pw151]⟩

private def pw154 := cornerPower qLo qHi (31813751/33554432:ℚ) (9190346175161,9190346175169) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (14323593/33554432:ℚ) (2594434203188,2594434203214) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (6647927/33554432:ℚ) (768547084788,768547084804) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (27619447/33554432:ℚ) (7345398014629,7345398014648) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw142,![pw154,pw155,pw156,pw157]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_01100110 : Fin 3 → ℚ := ![(-1370913/2097152:ℚ), (1255939/2097152:ℚ), (-8613097/8388608:ℚ)]

private def mixed_01100110 : ℚ := (46309/32768:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw16,pw158,pw125] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half false false

private def pw159 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (30628981/33554432:ℚ) (8653822771953,8653822771965) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (15508363/33554432:ℚ) (2942700304465,2942700304492) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (7560309/33554432:ℚ) (942314496328,942314496346) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (28531829/33554432:ℚ) (7733685346209,7733685346225) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw159,pw142,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (32241053/33554432:ℚ) (9386759305073,9386759305080) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (18090595/33554432:ℚ) (3756291189976,3756291190004) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (9172381/33554432:ℚ) (1280093376168,1280093376188) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (25949597/33554432:ℚ) (6654074153175,6654074153196) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw159,pw7,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw168.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw46.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001110 : Fin 3 → ℚ := ![(-154137/1048576:ℚ), (268235/1048576:ℚ), (-7514557/8388608:ℚ)]

private def mixed_011001110 : ℚ := (5139/65536:ℚ)

private def form_011001110 : CornerBilinear := cornerBilinearOf 2 shift_011001110 mixed_011001110

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001110) (cross:=mixed_011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001110) (ps:=profiles) box_011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw104,pw168,pw69] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_011001111 : RayRectangle := box_01100111.half false true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011001111) (main:=2) ![(14263/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_split box_01100111 false check_011001110 check_011001111

private theorem check_0110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw169 := cornerPower qLo qHi (28403177/33554432:ℚ) (7678487907290,7678487907306) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (9345559/33554432:ℚ) (1318610755553,1318610755574) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3237353/33554432:ℚ) (245683361406,245683361415) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (32597481/33554432:ℚ) (9551764312246,9551764312252) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (15609623/16777216:ℚ) (8919635682442,8919635682451) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3264745/16777216:ℚ) (746958902631,746958902647) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (929559/16777216:ℚ) (101996451409,101996451416) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw173,pw174,pw175,pw173]⟩

private def gap23Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw176 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-703181/2097152:ℚ), (300005/1048576:ℚ), (-15760957/16777216:ℚ)]

private def mixed_01101000 : ℚ := (-1967/32768:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt35 pt12 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw158,pw68,pw176] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw177 := cornerPower qLo qHi (32694989/33554432:ℚ) (9597089377148,9597089377154) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (9248051/33554432:ℚ) (1296871668151,1296871668172) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3334861/33554432:ℚ) (257514823803,257514823813) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (28500685/33554432:ℚ) (7720309798565,7720309798582) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw177,pw178,pw179,pw180]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01101001 : Fin 3 → ℚ := ![(-1071591/2097152:ℚ), (974083/2097152:ℚ), (-8067515/8388608:ℚ)]

private def mixed_01101001 : ℚ := (176337/131072:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt28 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw46,pw181,pw95] (by decide +kernel) (gx:=gap5Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw182 := cornerPower qLo qHi (15167629/16777216:ℚ) (8522659891980,8522659891992) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2658163/16777216:ℚ) (539275660198,539275660212) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (487565/16777216:ℚ) (36678210372,36678210377) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16216205/16777216:ℚ) (9475214317075,9475214317081) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw43,pw67,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (997899/1048576:ℚ) (9244899305766,9244899305774) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (116213/1048576:ℚ) (306065008975,306065008985) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (14859/1048576:ℚ) (11749569311,11749569315) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw186,pw187,pw188,pw186]⟩

private def gap25Cap : ℚ := 4*(pw89.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw89 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw190 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110101000 : Fin 3 → ℚ := ![(-661261/1048576:ℚ), (168953/262144:ℚ), (-8190149/8388608:ℚ)]

private def mixed_0110101000 : ℚ := (112327/65536:ℚ)

private def form_0110101000 : CornerBilinear := cornerBilinearOf 2 shift_0110101000 mixed_0110101000

private theorem check_0110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101000) (cross:=mixed_0110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101000) (ps:=profiles) box_0110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt38 pt16 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw47,pw189,pw190] (by decide +kernel) (gx:=gap7Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw191 := cornerPower qLo qHi (16279589/16777216:ℚ) (9533981434892,9533981434898) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2594779/16777216:ℚ) (519037165029,519037165042) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (550949/16777216:ℚ) (44518053474,44518053479) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (15231013/16777216:ℚ) (8579177826380,8579177826392) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw191,pw192,pw193,pw194]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw90.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101001 : Fin 3 → ℚ := ![(-50407/65536:ℚ), (10621/16384:ℚ), (-8192115/8388608:ℚ)]

private def mixed_0110101001 : ℚ := (128789/32768:ℚ)

private def form_0110101001 : CornerBilinear := cornerBilinearOf 2 shift_0110101001 mixed_0110101001

private theorem check_0110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101001) (cross:=mixed_0110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101001) (ps:=profiles) box_0110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt36 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw70,pw90,pw125] (by decide +kernel) (gx:=gap7Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw195 := cornerPower qLo qHi (16130875/16777216:ℚ) (9396311746480,9396311746487) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (646341/16777216:ℚ) (57339486897,57339486902) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (122053/16777216:ℚ) (4083931524,4083931527) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (16655163/16777216:ℚ) (9884940746393,9884940746397) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw89,pw3,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (32696701/33554432:ℚ) (9597885880755,9597885880761) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (2954883/33554432:ℚ) (212584869188,212584869196) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (190845/33554432:ℚ) (2764710464,2764710467) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (31648125/33554432:ℚ) (9114627637189,9114627637198) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw89,pw67,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw189.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-289785/524288:ℚ), (663765/1048576:ℚ), (-16298607/16777216:ℚ)]

private def mixed_01101010100 : ℚ := (12535/8192:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt39 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw68,pw189,pw95] (by decide +kernel) (gx:=gap27Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw204 := cornerPower qLo qHi (4061337/4194304:ℚ) (9502217889758,9502217889764) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (264039/4194304:ℚ) (124874278843,124874278850) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1895/4194304:ℚ) (49913736,49913739) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw89,pw89,![pw204,pw205,pw206,pw204]⟩

private def pw207 := cornerPower qLo qHi (16296777/16777216:ℚ) (9549940567109,9549940567115) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (480439/16777216:ℚ) (35832199094,35832199098) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (218295/16777216:ℚ) (10262994141,10262994145) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (16558921/16777216:ℚ) (9794560483431,9794560483436) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw203,pw3,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (16493839/16777216:ℚ) (9733616196660,9733616196664) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (807665/16777216:ℚ) (81626264478,81626264483) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (21233/16777216:ℚ) (255411607,255411610) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (16231695/16777216:ℚ) (9489563643885,9489563643891) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw203,pw89,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw216 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw216.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := 4*(pw203.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw203 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-17415/65536:ℚ), (-17507/262144:ℚ), (-8074071/8388608:ℚ)]

private def mixed_0110101010100 : ℚ := (-82589/4096:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw79,pw189,pw95] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def pw217 := cornerPower qLo qHi (32778835/33554432:ℚ) (9636127164668,9636127164674) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (1299885/33554432:ℚ) (57846712512,57846712517) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (251309/33554432:ℚ) (4276572851,4276572854) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw203,pw203,![pw217,pw218,pw219,pw217]⟩

private def pw220 := cornerPower qLo qHi (33109859/33554432:ℚ) (9790818710554,9790818710559) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (968861/33554432:ℚ) (36305179508,36305179513) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (444573/33554432:ℚ) (10562011241,10562011244) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (32585571/33554432:ℚ) (9546233563937,9546233563943) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw203,![pw220,pw221,pw222,pw223]⟩

private def gap30Cap : ℚ := 4*(pw215.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw215 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := 4*(pw215.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw215 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010 : Fin 3 → ℚ := ![(-27491/262144:ℚ), (17737/131072:ℚ), (-16105973/16777216:ℚ)]

private def mixed_01101010101010 : ℚ := (-41389/4096:ℚ)

private def form_01101010101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010101010 mixed_01101010101010

private theorem check_01101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010) (cross:=mixed_01101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010) (ps:=profiles) box_01101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt17 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw189,pw95] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def pw224 := cornerPower qLo qHi (8348603/8388608:ℚ) (9924519151472,9924519151476) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (302149/8388608:ℚ) (51541396047,51541396052) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (40005/8388608:ℚ) (2091171689,2091171692) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (8086459/8388608:ℚ) (9435157451148,9435157451155) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw89,![pw224,pw225,pw226,pw227]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw216.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011 : Fin 3 → ℚ := ![(3415/131072:ℚ), (-22409/262144:ℚ), (-8024045/8388608:ℚ)]

private def mixed_01101010101011 : ℚ := (-37855/2048:ℚ)

private def form_01101010101011 : CornerBilinear := cornerBilinearOf 2 shift_01101010101011 mixed_01101010101011

private theorem check_01101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011) (cross:=mixed_01101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011) (ps:=profiles) box_01101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw189,pw95] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0110101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 true check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def box_0110101010110 : RayRectangle := box_011010101011.half false false

private def pw228 := cornerPower qLo qHi (33107825/33554432:ℚ) (9789865423238,9789865423243) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (2543759/33554432:ℚ) (167651650311,167651650319) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (77681/33554432:ℚ) (665172396,665172399) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (31534961/33554432:ℚ) (9063025989520,9063025989529) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw203,pw67,![pw228,pw229,pw230,pw231]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw189.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010110 : Fin 3 → ℚ := ![(-40087/32768:ℚ), (489999/524288:ℚ), (-16673155/16777216:ℚ)]

private def mixed_0110101010110 : ℚ := (42929/4096:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt42 pt45 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw79,pw189,pw125] (by decide +kernel) (gx:=gap28Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private def box_01101010101110 : RayRectangle := box_0110101010111.half false false

private def pw232 := cornerPower qLo qHi (16600965/16777216:ℚ) (9834006052208,9834006052213) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (700539/16777216:ℚ) (65144973445,65144973450) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (45179/16777216:ℚ) (845259114,845259117) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (16207749/16777216:ℚ) (9467384393278,9467384393285) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw215,pw89,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (8331533/8388608:ℚ) (9892376010877,9892376010881) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (581363/8388608:ℚ) (145426679892,145426679899) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (8461/8388608:ℚ) (178249060,178249063) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (7872781/8388608:ℚ) (9043065825831,9043065825840) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw215,pw67,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw241 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw241.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101110 : Fin 3 → ℚ := ![(-79125/131072:ℚ), (396031/524288:ℚ), (-16510709/16777216:ℚ)]

private def mixed_01101010101110 : ℚ := (-4055/4096:ℚ)

private def form_01101010101110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101110 mixed_01101010101110

private theorem check_01101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101110) (cross:=mixed_01101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101110) (ps:=profiles) box_01101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw79,pw189,pw125] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_01101010101111 : RayRectangle := box_0110101010111.half false true

private def box_011010101011110 : RayRectangle := box_01101010101111.half true false

private def pw242 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (33285689/33554432:ℚ) (9873355426400,9873355426404) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1841607/33554432:ℚ) (100477973776,100477973783) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (6599/33554432:ℚ) (13356670,13356673) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (31974969/33554432:ℚ) (9264271336899,9264271336907) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw215,pw242,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (16756397/16777216:ℚ) (9980339195664,9980339195667) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (807251/16777216:ℚ) (81559958471,81559958477) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (20819/16777216:ℚ) (247563624,247563627) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (15969965/16777216:ℚ) (9248185910035,9248185910043) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw242,![pw247,pw248,pw249,pw250]⟩

private def gap35Cap : ℚ := 4*(pw240.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw240 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw189.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011110 : Fin 3 → ℚ := ![(1959/32768:ℚ), (71881/131072:ℚ), (-1023777/1048576:ℚ)]

private def mixed_011010101011110 : ℚ := (-34623/2048:ℚ)

private def form_011010101011110 : CornerBilinear := cornerBilinearOf 2 shift_011010101011110 mixed_011010101011110

private theorem check_011010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011110) (cross:=mixed_011010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011110) (ps:=profiles) box_011010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt48 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw189,pw125] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_011010101011111 : RayRectangle := box_01101010101111.half true true

private theorem check_011010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010101011111) (main:=2) ![(0:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101111 :=
  adaptiveCornerCheck_split box_01101010101111 true check_011010101011110 check_011010101011111

private theorem check_0110101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111 :=
  adaptiveCornerCheck_split box_0110101010111 false check_01101010101110 check_01101010101111

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_split box_011010101011 false check_0110101010110 check_0110101010111

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw251 := cornerPower qLo qHi (33257755/33554432:ℚ) (9860225789530,9860225789534) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4490981/33554432:ℚ) (412743273296,412743273308) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (751899/33554432:ℚ) (24291878441,24291878445) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (30112027/33554432:ℚ) (8423470720854,8423470720867) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw89,pw43,![pw251,pw252,pw253,pw254]⟩

private def shift_01101010110 : Fin 3 → ℚ := ![(-305001/524288:ℚ), (276439/524288:ℚ), (-2023465/2097152:ℚ)]

private def mixed_01101010110 : ℚ := (16339/8192:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt42 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw181,pw90,pw125] (by decide +kernel) (gx:=gap27Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101010111) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def pw255 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (31947145/33554432:ℚ) (9251497271650,9251497271658) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (7898743/33554432:ℚ) (1010041881892,1010041881910) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2587017/33554432:ℚ) (172192812483,172192812491) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (29849993/33554432:ℚ) (8307587750209,8307587750222) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw43,pw255,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (33246139/33554432:ℚ) (9854767894796,9854767894800) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (6599749/33554432:ℚ) (759738025203,759738025219) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1788859/33554432:ℚ) (95954931501,95954931507) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (29051835/33554432:ℚ) (7958273770503,7958273770519) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw67,pw255,![pw260,pw261,pw262,pw263]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw68.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101100 : Fin 3 → ℚ := ![(-23327/65536:ℚ), (402553/1048576:ℚ), (-1978731/2097152:ℚ)]

private def mixed_0110101100 : ℚ := (20469/32768:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 2 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt55 pt40 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw44,pw79,pw91] (by decide +kernel) (gx:=gap7Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110101101) (main:=2) ![(97/8192:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def box_011011000 : RayRectangle := box_01101100.half false false

private def pw264 := cornerPower qLo qHi (31451991/33554432:ℚ) (9025261244684,9025261244693) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (10491049/33554432:ℚ) (1583810935992,1583810936014) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (4189015/33554432:ℚ) (369630409665,369630409676) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (29354839/33554432:ℚ) (8090231114274,8090231114288) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw255,pw15,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (33012995/33554432:ℚ) (9745458908690,9745458908694) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (13124349/33554432:ℚ) (2258681400105,2258681400131) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (5750019/33554432:ℚ) (610648026225,610648026239) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (26721539/33554432:ℚ) (6970526068022,6970526068042) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw255,pw142,![pw268,pw269,pw270,pw271]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw47.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw272 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_011011000 : Fin 3 → ℚ := ![(-214127/1048576:ℚ), (599607/2097152:ℚ), (-3835219/4194304:ℚ)]

private def mixed_011011000 : ℚ := (21153/131072:ℚ)

private def form_011011000 : CornerBilinear := cornerBilinearOf 2 shift_011011000 mixed_011011000

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011000) (cross:=mixed_011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011000) (ps:=profiles) box_011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt32 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw272,pw70,pw69] (by decide +kernel) (gx:=gap38Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011011001) (main:=2) ![(4705/131072:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101101) (main:=2) ![(4705/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def box_0111000 : RayRectangle := box_011100.half false false

private def box_01110000 : RayRectangle := box_0111000.half true false

private def pw273 := cornerPower qLo qHi (15213707/16777216:ℚ) (8563732816254,8563732816266) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (12049269/16777216:ℚ) (5917619890887,5917619890910) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (6825099/16777216:ℚ) (2403788796829,2403788796855) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (13116555/16777216:ℚ) (6769667406045,6769667406066) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw126,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (32708785/33554432:ℚ) (9603508624540,9603508624545) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (21817167/33554432:ℚ) (5054623667611,5054623667637) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (11737265/33554432:ℚ) (1892200185715,1892200185739) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (24320177/33554432:ℚ) (6004114044361,6004114044384) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw142,pw126,![pw277,pw278,pw279,pw280]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_01110000 : Fin 3 → ℚ := ![(-61841/524288:ℚ), (252853/1048576:ℚ), (-3704613/4194304:ℚ)]

private def mixed_01110000 : ℚ := (12629/262144:ℚ)

private def form_01110000 : CornerBilinear := cornerBilinearOf 2 shift_01110000 mixed_01110000

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110000) (cross:=mixed_01110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110000) (ps:=profiles) box_01110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt59 pt30 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw281,pw272,pw103] (by decide +kernel) (gx:=gap17Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_01110001 : RayRectangle := box_0111000.half true true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01110001) (main:=2) ![(109149/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 true check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0111001) (main:=2) ![(14263/131072:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw282 := cornerPower qLo qHi (18801515/33554432:ℚ) (3992928331480,3992928331507) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (23141525/33554432:ℚ) (5549498688592,5549498688617) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (43967339/33554432:ℚ) (15347702015905,15347702015952) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw282,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (13390061/16777216:ℚ) (6994762740454,6994762740474) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (5001453/16777216:ℚ) (1468608845774,1468608845796) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (7581459/16777216:ℚ) (2839488238934,2839488238961) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (17584365/16777216:ℚ) (10773182157070,10773182157078) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(523815/4194304:ℚ), (159575/4194304:ℚ), (-894439/1048576:ℚ)]

private def mixed_10000 : ℚ := (90851/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw33,pw281,pw289] (by decide +kernel) (gx:=gap16Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw290 := cornerPower qLo qHi (11333075/16777216:ℚ) (5369904447419,5369904447444) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (13832749/16777216:ℚ) (7364818948138,7364818948156) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (19721683/16777216:ℚ) (12921190519338,12921190519363) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw290,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (15504683/16777216:ℚ) (8824780914058,8824780914069) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (7116075/16777216:ℚ) (2568231400675,2568231400701) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (9661141/16777216:ℚ) (4169634617389,4169634617416) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw293,pw294,pw295,pw293]⟩

private def pw296 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-399549/4194304:ℚ), (387305/4194304:ℚ), (-3346915/4194304:ℚ)]

private def mixed_10001 : ℚ := (-364609/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw31,pw56,pw296] (by decide +kernel) (gx:=gap18Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw297 := cornerPower qLo qHi (6222751/8388608:ℚ) (6229002610707,6229002610730) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (2028447/8388608:ℚ) (1053971909121,1053971909140) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (3214433/8388608:ℚ) (2186389680259,2186389680284) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (9368479/8388608:ℚ) (11913660302422,11913660302439) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (14601191/16777216:ℚ) (8023736433693,8023736433708) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (2018279/16777216:ℚ) (348536815441,348536815452) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (4273177/16777216:ℚ) (1144409321541,1144409321561) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (16698343/16777216:ℚ) (9925590310062,9925590310065) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(232153/1048576:ℚ), (-118381/2097152:ℚ), (-7551849/8388608:ℚ)]

private def mixed_1001000 : ℚ := (14961/65536:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw44,pw19,pw305] (by decide +kernel) (gx:=gap23Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw306 := cornerPower qLo qHi (1958309/2097152:ℚ) (8971177372146,8971177372156) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (385445/2097152:ℚ) (682330227722,682330227738) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (663131/2097152:ℚ) (1612390699272,1612390699295) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw306,pw307,pw308,pw306]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(-137427/1048576:ℚ), (62185/2097152:ℚ), (-7182269/8388608:ℚ)]

private def mixed_1001001 : ℚ := (-60361/131072:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt62 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw168,pw32,pw92] (by decide +kernel) (gx:=gap24Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw309 := cornerPower qLo qHi (15870493/16777216:ℚ) (9157052035318,9157052035326) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1190429/16777216:ℚ) (150956596932,150956596939) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3003875/16777216:ℚ) (654595055905,654595055920) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw309,pw310,pw311,pw309]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(62801/524288:ℚ), (-394745/2097152:ℚ), (-7828213/8388608:ℚ)]

private def mixed_10010100 : ℚ := (-46707/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw68,pw158,pw96] (by decide +kernel) (gx:=gap23Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw312 := cornerPower qLo qHi (7866167/8388608:ℚ) (9031027559015,9031027559024) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1847/8388608:ℚ) (15974918,15974921) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (522441/8388608:ℚ) (122768164757,122768164764) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (8390455/8388608:ℚ) (10003489988152,10003489988155) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw67,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (15345775/16777216:ℚ) (8681858574079,8681858574091) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (665711/16777216:ℚ) (60086845524,60086845529) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (2480017/16777216:ℚ) (483126357946,483126357959) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (16394351/16777216:ℚ) (9640724978273,9640724978279) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (16075925/16777216:ℚ) (9345629827027,9345629827034) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (347285/16777216:ℚ) (21422466162,21422466166) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1749867/16777216:ℚ) (277983339930,277983339940) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw320,pw321,pw322,pw320]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(424017/1048576:ℚ), (-474347/1048576:ℚ), (-16210375/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (62623/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw90,pw181,pw190] (by decide +kernel) (gx:=gap25Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw323 := cornerPower qLo qHi (8074909/8388608:ℚ) (9413806843670,9413806843677) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (51555/8388608:ℚ) (3125961598,3125961602) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (313699/8388608:ℚ) (54698868671,54698868676) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (8337053/8388608:ℚ) (9902766067357,9902766067361) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw89,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (15840483/16777216:ℚ) (9129623038117,9129623038126) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (111843/16777216:ℚ) (3555867155,3555867159) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1461021/16777216:ℚ) (208852271462,208852271471) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (16364771/16777216:ℚ) (9613169793775,9613169793780) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw89,pw67,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (32508977/33554432:ℚ) (9510693214910,9510693214916) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (3121/33554432:ℚ) (4076553,4076556) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (2094031/33554432:ℚ) (123165712569,123165712575) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw89,pw89,![pw331,pw332,pw333,pw331]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(20119/32768:ℚ), (-38835/65536:ℚ), (-4089347/4194304:ℚ)]

private def mixed_100101010100 : ℚ := (6957/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw79,pw190] (by decide +kernel) (gx:=gap29Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def pw334 := cornerPower qLo qHi (32445915/33554432:ℚ) (9481468582193,9481468582200) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (59941/33554432:ℚ) (441044067,441044070) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (1632805/33554432:ℚ) (83030289314,83030289320) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (32970203/33554432:ℚ) (9725444893050,9725444893055) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw203,pw89,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (8282753/8388608:ℚ) (9800734647937,9800734647941) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (105855/8388608:ℚ) (9776654101,9776654104) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (236927/8388608:ℚ) (35056912731,35056912736) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (8151681/8388608:ℚ) (9556057377759,9556057377765) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw203,pw3,![pw338,pw339,pw340,pw341]⟩

private def gap40Cap : ℚ := 4*(pw203.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw203 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(14321/262144:ℚ), (-59265/524288:ℚ), (-16105973/16777216:ℚ)]

private def mixed_1001010101010 : ℚ := (-12693/1024:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 2 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt17 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw95] (by decide +kernel) (gx:=gap31Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def pw342 := cornerPower qLo qHi (33429899/33554432:ℚ) (9941240022346,9941240022349) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (124533/33554432:ℚ) (1405411218,1405411222) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1173109/33554432:ℚ) (49163449532,49163449536) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (32381323/33554432:ℚ) (9451569332351,9451569332357) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw89,pw3,![pw342,pw343,pw344,pw345]⟩

private def shift_1001010101011 : Fin 3 → ℚ := ![(-36743/262144:ℚ), (9377/65536:ℚ), (-16054909/16777216:ℚ)]

private def mixed_1001010101011 : ℚ := (-235825/8192:ℚ)

private def form_1001010101011 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011 mixed_1001010101011

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011) (cross:=mixed_1001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011) (ps:=profiles) box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw95] (by decide +kernel) (gx:=gap32Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw346 := cornerPower qLo qHi (32833333/33554432:ℚ) (9661532191198,9661532191203) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (327477/33554432:ℚ) (6506139781,6506139785) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (2818251/33554432:ℚ) (197217086662,197217086670) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (31784757/33554432:ℚ) (9177074421128,9177074421136) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw67,pw89,![pw346,pw347,pw348,pw349]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(86615/131072:ℚ), (-450251/524288:ℚ), (-2047743/2097152:ℚ)]

private def mixed_100101010110 : ℚ := (4579/512:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt71 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw68,pw95] (by decide +kernel) (gx:=gap33Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw350 := cornerPower qLo qHi (32965141/33554432:ℚ) (9723078376829,9723078376834) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (65003/33554432:ℚ) (501519229,501519232) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1637867/33554432:ℚ) (83438643310,83438643316) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (32440853/33554432:ℚ) (9479124154200,9479124154207) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw89,pw203,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (4150007/4194304:ℚ) (9833126323935,9833126323939) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (21239/4194304:ℚ) (2299734097,2299734100) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (306441/4194304:ℚ) (158119871406,158119871413) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3953399/4194304:ℚ) (9105074250032,9105074250041) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw67,pw203,![pw354,pw355,pw356,pw357]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(189407/262144:ℚ), (-283461/262144:ℚ), (-16498615/16777216:ℚ)]

private def mixed_1001010101110 : ℚ := (89441/8192:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw79,pw95] (by decide +kernel) (gx:=gap33Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def pw358 := cornerPower qLo qHi (33221987/33554432:ℚ) (9843423404735,9843423404739) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (70301/33554432:ℚ) (567833297,567833300) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1381021/33554432:ℚ) (63673075409,63673075414) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (32435555/33554432:ℚ) (9476670653724,9476670653731) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw89,pw215,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (4174269/4194304:ℚ) (9924396682232,9924396682236) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (12733/4194304:ℚ) (1022100698,1022100701) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (282179/4194304:ℚ) (138742539415,138742539422) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (3944893/4194304:ℚ) (9074044109128,9074044109137) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw67,pw215,![pw362,pw363,pw364,pw365]⟩

private def shift_10010101011110 : Fin 3 → ℚ := ![(414873/524288:ℚ), (-47131/32768:ℚ), (-8296101/8388608:ℚ)]

private def mixed_10010101011110 : ℚ := (31375/2048:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw79,pw125] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def box_1001010101111100 : RayRectangle := box_100101010111110.half true false

private def pw366 := cornerPower qLo qHi (16668483/16777216:ℚ) (9897473599893,9897473599897) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (43197/16777216:ℚ) (787245151,787245154) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (633021/16777216:ℚ) (55477905211,55477905216) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (16209731/16777216:ℚ) (9469219433055,9469219433062) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw89,pw240,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (16650347/16777216:ℚ) (9880410791059,9880410791063) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (4203/16777216:ℚ) (19601784,19601787) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (913301/16777216:ℚ) (99183505117,99183505123) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (15994987/16777216:ℚ) (9271162868091,9271162868099) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw242,pw215,![pw370,pw371,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (4177911/4194304:ℚ) (9938124244230,9938124244233) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (9/4194304:ℚ) (10368,10371) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (213001/4194304:ℚ) (88841828591,88841828597) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (3997687/4194304:ℚ) (9267268840173,9267268840180) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw242,pw240,![pw374,pw375,pw376,pw377]⟩

private def pw378 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw379 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw379.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw379 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101111100 : Fin 3 → ℚ := ![(168207/262144:ℚ), (-34213/65536:ℚ), (-16486855/16777216:ℚ)]

private def mixed_1001010101111100 : ℚ := (-7615/1024:ℚ)

private def form_1001010101111100 : CornerBilinear := cornerBilinearOf 2 shift_1001010101111100 mixed_1001010101111100

private theorem check_1001010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111100) (cross:=mixed_1001010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111100) (ps:=profiles) box_1001010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw125] (by decide +kernel) (gx:=gap36Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1001010101111101 : RayRectangle := box_100101010111110.half true true

private def box_10010101011111010 : RayRectangle := box_1001010101111101.half false false

private def pw380 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (33394479/33554432:ℚ) (9924550710944,9924550710948) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (28881/33554432:ℚ) (138634633,138634636) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (1470673/33554432:ℚ) (70347781126,70347781132) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (32214831/33554432:ℚ) (9374662019419,9374662019426) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw380,pw240,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (33498241/33554432:ℚ) (9973470867793,9973470867796) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (56191/33554432:ℚ) (398118480,398118483) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (1366911/33554432:ℚ) (62645059215,62645059220) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (32187521/33554432:ℚ) (9362068916744,9362068916751) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw380,pw3,![pw385,pw386,pw387,pw388]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw189.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := 4*(pw378.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw378 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011111010 : Fin 3 → ℚ := ![(31365/65536:ℚ), (15919/65536:ℚ), (-16379315/16777216:ℚ)]

private def mixed_10010101011111010 : ℚ := (-10829/512:ℚ)

private def form_10010101011111010 : CornerBilinear := cornerBilinearOf 2 shift_10010101011111010 mixed_10010101011111010

private theorem check_10010101011111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011111010) (cross:=mixed_10010101011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011111010) (ps:=profiles) box_10010101011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt77 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw125] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_10010101011111011 : RayRectangle := box_1001010101111101.half false true

private theorem check_10010101011111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10010101011111011) (main:=2) ![(5853/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111101 :=
  adaptiveCornerCheck_split box_1001010101111101 false check_10010101011111010 check_10010101011111011

private theorem check_100101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_split box_100101010111110 true check_1001010101111100 check_1001010101111101

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private theorem check_100101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101010111111) (main:=2) ![(1959/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 false check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

private theorem check_100101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 true check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw389 := cornerPower qLo qHi (32929245/33554432:ℚ) (9706302874342,9706302874347) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (1471965/33554432:ℚ) (70445758852,70445758857) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (4819491/33554432:ℚ) (461609655549,461609655561) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (30832093/33554432:ℚ) (8744954745015,8744954745026) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw43,pw67,![pw389,pw390,pw391,pw392]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(271611/524288:ℚ), (-683765/1048576:ℚ), (-4082395/4194304:ℚ)]

private def mixed_1001010110 : ℚ := (272041/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt68 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw79,pw47,pw95] (by decide +kernel) (gx:=gap26Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def pw393 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (32530675/33554432:ℚ) (9520756327483,9520756327489) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (1073395/33554432:ℚ) (42706737744,42706737749) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (4169485/33554432:ℚ) (366902788700,366902788711) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (31482099/33554432:ℚ) (9038958517312,9038958517321) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw393,pw67,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (16587545/16777216:ℚ) (9821409086784,9821409086789) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (334617/16777216:ℚ) (20197206327,20197206331) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (1762535/16777216:ℚ) (281179720310,281179720319) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (15538969/16777216:ℚ) (8855730694088,8855730694099) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw393,pw89,![pw398,pw399,pw400,pw401]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw90.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011100 : Fin 3 → ℚ := ![(219599/524288:ℚ), (-231331/524288:ℚ), (-8064111/8388608:ℚ)]

private def mixed_100101011100 : ℚ := (9267/4096:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 2 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt78 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw68,pw125] (by decide +kernel) (gx:=gap44Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private def box_1001010111010 : RayRectangle := box_100101011101.half true false

private def pw402 := cornerPower qLo qHi (16424415/16777216:ℚ) (9668760847965,9668760847970) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (433631/16777216:ℚ) (30458899591,30458899596) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (1925665/16777216:ℚ) (323530096686,323530096696) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (15637983/16777216:ℚ) (8945334348427,8945334348437) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw393,pw242,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (16618469/16777216:ℚ) (9850445503808,9850445503812) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (627685/16777216:ℚ) (54738532460,54738532465) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (2255899/16777216:ℚ) (415779707909,415779707920) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (15307749/16777216:ℚ) (8647785718082,8647785718093) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw43,pw242,![pw406,pw407,pw408,pw409]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw79.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw410 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw410.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw410 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111010 : Fin 3 → ℚ := ![(83783/262144:ℚ), (-87397/262144:ℚ), (-15955913/16777216:ℚ)]

private def mixed_1001010111010 : ℚ := (5231/4096:ℚ)

private def form_1001010111010 : CornerBilinear := cornerBilinearOf 2 shift_1001010111010 mixed_1001010111010

private theorem check_1001010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111010) (cross:=mixed_1001010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111010) (ps:=profiles) box_1001010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt91 pt88 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw181,pw125] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1001010111011 : RayRectangle := box_100101011101.half true true

private theorem check_1001010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001010111011) (main:=2) ![(11877/524288:ℚ), (1/256:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_split box_100101011101 true check_1001010111010 check_1001010111011

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def box_10010101111000 : RayRectangle := box_1001010111100.half false false

private def pw411 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (16499361/16777216:ℚ) (9738781673072,9738781673077) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (246433/16777216:ℚ) (12437422894,12437422898) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (1588575/16777216:ℚ) (238481445459,238481445468) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (15712929/16777216:ℚ) (9013378566576,9013378566586) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw411,pw89,![pw412,pw413,pw414,pw415]⟩

private def pw416 := cornerPower qLo qHi (16673819/16777216:ℚ) (9902495912572,9902495912576) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (158747/16777216:ℚ) (6194597941,6194597944) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (1414117/16777216:ℚ) (198325481331,198325481340) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (15625243/16777216:ℚ) (8933786508554,8933786508564) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw411,pw203,![pw416,pw417,pw418,pw419]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw90.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111000 : Fin 3 → ℚ := ![(132369/262144:ℚ), (-175807/262144:ℚ), (-16270463/16777216:ℚ)]

private def mixed_10010101111000 : ℚ := (17807/4096:ℚ)

private def form_10010101111000 : CornerBilinear := cornerBilinearOf 2 shift_10010101111000 mixed_10010101111000

private theorem check_10010101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111000) (cross:=mixed_10010101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111000) (ps:=profiles) box_10010101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw68,pw125] (by decide +kernel) (gx:=gap47Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_10010101111001 : RayRectangle := box_1001010111100.half false true

private theorem check_10010101111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10010101111001) (main:=2) ![(1109/65536:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_split box_1001010111100 false check_10010101111000 check_10010101111001

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private theorem check_1001010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001010111101) (main:=2) ![(11877/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101011111) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def box_100101100 : RayRectangle := box_10010110.half false false

private def pw420 := cornerPower qLo qHi (15204785/16777216:ℚ) (8555774251263,8555774251275) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (2621873/16777216:ℚ) (527653302429,527653302442) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (4718159/16777216:ℚ) (1338964776008,1338964776030) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (16253361/16777216:ℚ) (9509647614858,9509647614864) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw255,pw15,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (509591/524288:ℚ) (9559355574655,9559355574661) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (50839/524288:ℚ) (247652048916,247652048925) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (113001/524288:ℚ) (878298412809,878298412827) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (476823/524288:ℚ) (8603583567806,8603583567817) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw255,pw43,![pw424,pw425,pw426,pw427]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(63761/131072:ℚ), (-138769/262144:ℚ), (-8212699/8388608:ℚ)]

private def mixed_100101100 : ℚ := (167175/65536:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw47,pw158,pw95] (by decide +kernel) (gx:=gap37Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw428 := cornerPower qLo qHi (31498699/33554432:ℚ) (9046513765923,9046513765932) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (4235723/33554432:ℚ) (376183978851,376183978862) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (8347189/33554432:ℚ) (1102428344484,1102428344503) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw255,pw255,![pw428,pw429,pw430,pw428]⟩

private def pw431 := cornerPower qLo qHi (32408615/33554432:ℚ) (9464198383529,9464198383536) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (5145639/33554432:ℚ) (512092330022,512092330035) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (9534425/33554432:ℚ) (1361095840642,1361095840663) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (30311463/33554432:ℚ) (8512066561864,8512066561877) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw15,pw255,![pw431,pw432,pw433,pw434]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw47.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011010 : Fin 3 → ℚ := ![(89517/524288:ℚ), (-80927/1048576:ℚ), (-3845061/4194304:ℚ)]

private def mixed_1001011010 : ℚ := (6729/32768:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt97 pt67 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw47,pw57,pw95] (by decide +kernel) (gx:=gap48Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half true false

private def pw435 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (32052583/33554432:ℚ) (9299938478575,9299938478583) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (3741031/33554432:ℚ) (308967907182,308967907193) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (7793305/33554432:ℚ) (988755812185,988755812203) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (31004007/33554432:ℚ) (8822363829517,8822363829527) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw255,pw435,![pw436,pw437,pw438,pw439]⟩

private def pw440 := cornerPower qLo qHi (16477055/16777216:ℚ) (9717922052626,9717922052631) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (2321279/16777216:ℚ) (435039823814,435039823826) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (4494465/16777216:ℚ) (1239752664881,1239752664902) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (14904191/16777216:ℚ) (8289240089209,8289240089223) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw15,pw435,![pw440,pw441,pw442,pw443]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw181.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010110110 : Fin 3 → ℚ := ![(94497/524288:ℚ), (-54763/524288:ℚ), (-15466041/16777216:ℚ)]

private def mixed_10010110110 : ℚ := (8389/32768:ℚ)

private def form_10010110110 : CornerBilinear := cornerBilinearOf 2 shift_10010110110 mixed_10010110110

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110110) (cross:=mixed_10010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110110) (ps:=profiles) box_10010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt98 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw181,pw168,pw125] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_10010110111 : RayRectangle := box_1001011011.half true true

private def box_100101101110 : RayRectangle := box_10010110111.half false false

private def pw444 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (32501779/33554432:ℚ) (9507355789434,9507355789440) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (4190227/33554432:ℚ) (369799927008,369799927019) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (8392685/33554432:ℚ) (1111967141178,1111967141197) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (30404627/33554432:ℚ) (8553570117275,8553570117287) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw444,pw435,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (16528863/16777216:ℚ) (9766396032007,9766396032011) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (1848799/16777216:ℚ) (303301845956,303301845966) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (3918369/16777216:ℚ) (997503897091,997503897109) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (14955999/16777216:ℚ) (8334955563974,8334955563988) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw444,pw43,![pw449,pw450,pw451,pw452]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw47.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101110 : Fin 3 → ℚ := ![(50781/262144:ℚ), (-68717/524288:ℚ), (-121447/131072:ℚ)]

private def mixed_100101101110 : ℚ := (2647/8192:ℚ)

private def form_100101101110 : CornerBilinear := cornerBilinearOf 2 shift_100101101110 mixed_100101101110

private theorem check_100101101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101110) (cross:=mixed_100101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101110) (ps:=profiles) box_100101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt96 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw68,pw158,pw91] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_100101101111 : RayRectangle := box_10010110111.half false true

private theorem check_100101101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101101111) (main:=2) ![(46077/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (27741/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_split box_10010110111 false check_100101101110 check_100101101111

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 true check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def pw453 := cornerPower qLo qHi (8081925/8388608:ℚ) (9426774054042,9426774054049) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (479749/8388608:ℚ) (107252005402,107252005408) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1355259/8388608:ℚ) (556207115656,556207115670) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (7819781/8388608:ℚ) (8946765975122,8946765975132) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw43,pw393,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (33183595/33554432:ℚ) (9825400140406,9825400140410) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (2774891/33554432:ℚ) (192429570873,192429570882) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (6662293/33554432:ℚ) (771181070507,771181070524) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (30037867/33554432:ℚ) (8390613809201,8390613809214) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw255,pw393,![pw457,pw458,pw459,pw460]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw79.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111000 : Fin 3 → ℚ := ![(121755/524288:ℚ), (-12039/65536:ℚ), (-7850247/8388608:ℚ)]

private def mixed_10010111000 : ℚ := (16943/32768:ℚ)

private def form_10010111000 : CornerBilinear := cornerBilinearOf 2 shift_10010111000 mixed_10010111000

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111000) (cross:=mixed_10010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111000) (ps:=profiles) box_10010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt103 pt96 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw68,pw70,pw125] (by decide +kernel) (gx:=gap37Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private def box_100101110010 : RayRectangle := box_10010111001.half false false

private def pw461 := cornerPower qLo qHi (16375971/16777216:ℚ) (9623599705006,9623599705012) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (1171619/16777216:ℚ) (147193545041,147193545048) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (3022685/16777216:ℚ) (661103731775,661103731790) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (15327395/16777216:ℚ) (8665383165678,8665383165689) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw435,pw393,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower qLo qHi (16670687/16777216:ℚ) (9899547919404,9899547919408) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (942047/16777216:ℚ) (104176770032,104176770038) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (2727969/16777216:ℚ) (561893547872,561893547886) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (15097823/16777216:ℚ) (8460575298809,8460575298821) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw435,pw67,![pw465,pw466,pw467,pw468]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw68.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw90.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110010 : Fin 3 → ℚ := ![(136385/524288:ℚ), (-125709/524288:ℚ), (-15803507/16777216:ℚ)]

private def mixed_100101110010 : ℚ := (12113/16384:ℚ)

private def form_100101110010 : CornerBilinear := cornerBilinearOf 2 shift_100101110010 mixed_100101110010

private theorem check_100101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110010) (cross:=mixed_100101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110010) (ps:=profiles) box_100101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt88 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw79,pw47,pw91] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_100101110011 : RayRectangle := box_10010111001.half false true

private theorem check_100101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101110011) (main:=2) ![(53791/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (24711/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_split box_10010111001 false check_100101110010 check_100101110011

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001011101) (main:=2) ![(72011/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101111) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def box_10011000 : RayRectangle := box_1001100.half true false

private def pw469 := cornerPower qLo qHi (14435311/16777216:ℚ) (7879739371897,7879739371913) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (3949551/16777216:ℚ) (1010114643219,1010114643237) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (6536209/16777216:ℚ) (2244532596933,2244532596959) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (16532463/16777216:ℚ) (9769767666649,9769767666654) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw142,![pw469,pw470,pw471,pw472]⟩

private def pw473 := cornerPower qLo qHi (14546887/16777216:ℚ) (7976490300895,7976490300910) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (6158279/16777216:ℚ) (2042341553298,2042341553322) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (8521785/16777216:ℚ) (3417597828106,3417597828134) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (16644039/16777216:ℚ) (9874478611874,9874478611877) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw142,pw7,![pw473,pw474,pw475,pw476]⟩

private def pw477 := cornerPower qLo qHi (31124095/33554432:ℚ) (8876586037501,8876586037511) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (10152575/33554432:ℚ) (1503589130935,1503589130958) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (15013249/33554432:ℚ) (2795193638264,2795193638291) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw142,pw142,![pw477,pw478,pw479,pw477]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(3027/262144:ℚ), (-56853/1048576:ℚ), (-7109517/8388608:ℚ)]

private def mixed_10011000 : ℚ := (60179/262144:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw46,pw141,pw176] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def pw480 := cornerPower qLo qHi (16598661/16777216:ℚ) (9831842930411,9831842930415) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (4015749/16777216:ℚ) (1037079972893,1037079972912) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (6470011/16777216:ℚ) (2208609510102,2208609510128) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (14501509/16777216:ℚ) (7937089093815,7937089093831) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw142,pw15,![pw480,pw481,pw482,pw483]⟩

private def shift_10011001 : Fin 3 → ℚ := ![(252741/524288:ℚ), (-17865/32768:ℚ), (-4326999/4194304:ℚ)]

private def mixed_10011001 : ℚ := (389095/262144:ℚ)

private def form_10011001 : CornerBilinear := cornerBilinearOf 2 shift_10011001 mixed_10011001

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011001) (cross:=mixed_10011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011001) (ps:=profiles) box_10011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt67 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw168,pw32,pw95] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw484 := cornerPower qLo qHi (33025507/33554432:ℚ) (9751313697479,9751313697484) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (12053987/33554432:ℚ) (1973764274680,1973764274704) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (17306141/33554432:ℚ) (3501423011125,3501423011153) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (28831203/33554432:ℚ) (7862693987238,7862693987254) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw7,pw142,![pw484,pw485,pw486,pw487]⟩

private def shift_10011010 : Fin 3 → ℚ := ![(29785/262144:ℚ), (24291/2097152:ℚ), (-7430613/8388608:ℚ)]

private def mixed_10011010 : ℚ := (3545/65536:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt109 pt64 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw272,pw104,pw95] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half true false

private def box_1001101100 : RayRectangle := box_100110110.half false false

private def pw488 := cornerPower qLo qHi (32154777/33554432:ℚ) (9346978342349,9346978342356) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (9086105/33554432:ℚ) (1261061983918,1261061983939) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (13982567/33554432:ℚ) (2497214962546,2497214962572) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (30057625/33554432:ℚ) (8399363045606,8399363045619) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw142,pw159,![pw488,pw489,pw490,pw491]⟩

private def pw492 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (32073875/33554432:ℚ) (9309731954375,9309731954382) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (11102355/33554432:ℚ) (1732556408141,1732556408165) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (16160621/33554432:ℚ) (3141263165521,3141263165548) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (29976723/33554432:ℚ) (8363559355600,8363559355613) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw492,pw142,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower qLo qHi (33099553/33554432:ℚ) (9785988886992,9785988886996) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (10030881/33554432:ℚ) (1475123989488,1475123989510) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (15134943/33554432:ℚ) (2831189503891,2831189503918) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (28905249/33554432:ℚ) (7894723858527,7894723858542) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw492,pw159,![pw497,pw498,pw499,pw500]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw46.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(32205/262144:ℚ), (-6065/524288:ℚ), (-15012435/16777216:ℚ)]

private def mixed_1001101100 : ℚ := (1251/16384:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt112 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw57,pw16,pw91] (by decide +kernel) (gx:=gap55Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half false true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001101101) (main:=2) ![(4365/16384:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 false check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half true true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted (r:=box_100110111) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 true check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw501 := cornerPower qLo qHi (32262647/33554432:ℚ) (9396725826678,9396725826684) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (7096823/33554432:ℚ) (852409184386,852409184403) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (11777545/33554432:ℚ) (1902502721154,1902502721178) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (30165495/33554432:ℚ) (8447189342266,8447189342278) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw159,pw15,![pw501,pw502,pw503,pw504]⟩

private def pw505 := cornerPower qLo qHi (33327511/33554432:ℚ) (9893024800984,9893024800988) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (6064535/33554432:ℚ) (664428618562,664428618577) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (10712681/33554432:ℚ) (1637169403781,1637169403804) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (29133207/33554432:ℚ) (7993632348165,7993632348180) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw159,pw255,![pw505,pw506,pw507,pw508]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(162101/1048576:ℚ), (-70323/1048576:ℚ), (-119629/131072:ℚ)]

private def mixed_1001110000 : ℚ := (10807/65536:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt98 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw70,pw46,pw91] (by decide +kernel) (gx:=gap56Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001110001) (main:=2) ![(20383/131072:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted (r:=box_100111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10011101) (main:=2) ![(109149/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001111) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw509 := cornerPower qLo qHi (26576371/33554432:ℚ) (6910601786399,6910601786419) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (18187763/33554432:ℚ) (3788319194400,3788319194428) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (23755277/33554432:ℚ) (5784579619055,5784579619079) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (34964979/33554432:ℚ) (10674424920134,10674424920141) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw7,pw108,![pw509,pw510,pw511,pw512]⟩

private def pw513 := cornerPower qLo qHi (26925107/33554432:ℚ) (7054878610135,7054878610155) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (31795149/33554432:ℚ) (9181830455820,9181830455829) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (35313715/33554432:ℚ) (10843659971512,10843659971520) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw108,pw0,![pw513,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (15466157/16777216:ℚ) (8790051448275,8790051448286) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (11271853/16777216:ℚ) (5323999652032,5323999652058) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (13893971/16777216:ℚ) (7416548839194,7416548839212) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw108,pw108,![pw516,pw517,pw518,pw516]⟩

private def shift_101000 : Fin 3 → ℚ := ![(-452597/4194304:ℚ), (478055/4194304:ℚ), (-764751/1048576:ℚ)]

private def mixed_101000 : ℚ := (-48493/524288:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw45,pw125,pw305] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw519 := cornerPower qLo qHi (453121/524288:ℚ) (7935669051159,7935669051174) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (322049/524288:ℚ) (4618978235146,4618978235173) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (398847/524288:ℚ) (6482823038273,6482823038295) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (518657/524288:ℚ) (9830306131586,9830306131590) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw126,pw108,![pw519,pw520,pw521,pw522]⟩

private def pw523 := cornerPower qLo qHi (32928463/33554432:ℚ) (9705937536387,9705937536392) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (16151247/33554432:ℚ) (3138375701874,3138375701902) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (21597489/33554432:ℚ) (4974194541915,4974194541942) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (28734159/33554432:ℚ) (7820788747587,7820788747603) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw126,pw7,![pw523,pw524,pw525,pw526]⟩

private def pw527 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_1010010 : Fin 3 → ℚ := ![(1186607/2097152:ℚ), (-2255795/4194304:ℚ), (-2431995/2097152:ℚ)]

private def mixed_1010010 : ℚ := (126069/131072:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt64 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw18,pw527,pw176] (by decide +kernel) (gx:=gap39Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw528 := cornerPower qLo qHi (15475749/16777216:ℚ) (8798693481447,8798693481458) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (9184293/16777216:ℚ) (3848187814158,3848187814185) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (11787227/16777216:ℚ) (5714946575588,5714946575613) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw126,pw126,![pw528,pw529,pw530,pw528]⟩

private def pw531 := cornerPower qLo qHi (32879771/33554432:ℚ) (9683199407355,9683199407360) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (20296859/33554432:ℚ) (4507848499207,4507848499234) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (25840485/33554432:ℚ) (6609783326700,6609783326721) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (28685467/33554432:ℚ) (7799793871474,7799793871490) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw108,pw126,![pw531,pw532,pw533,pw534]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(47591/524288:ℚ), (123913/2097152:ℚ), (-1799889/2097152:ℚ)]

private def mixed_10100110 : ℚ := (4297/262144:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt122 pt119 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw31,pw56,pw95] (by decide +kernel) (gx:=gap57Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half true false

private def box_1010011100 : RayRectangle := box_101001110.half false false

private def pw535 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (31936685/33554432:ℚ) (9246696743121,9246696743129) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (17256621/33554432:ℚ) (3485556544962,3485556544990) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (22589267/33554432:ℚ) (5341063678359,5341063678385) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (29839533/33554432:ℚ) (8302974182869,8302974182882) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw126,pw535,![pw536,pw537,pw538,pw539]⟩

private def pw540 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (15957743/16777216:ℚ) (9236970462072,9236970462080) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (9666287/16777216:ℚ) (4173155292913,4173155292940) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (12353809/16777216:ℚ) (6156421526773,6156421526796) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (14909167/16777216:ℚ) (8293626891676,8293626891689) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw540,pw126,![pw541,pw542,pw543,pw544]⟩

private def pw545 := cornerPower qLo qHi (32899133/33554432:ℚ) (9692238692500,9692238692505) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (18219069/33554432:ℚ) (3798659476424,3798659476452) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (23723971/33554432:ℚ) (5772501736118,5772501736142) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (28704829/33554432:ℚ) (7808139828214,7808139828230) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw540,pw535,![pw545,pw546,pw547,pw548]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw18.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw33.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(24997/262144:ℚ), (47989/1048576:ℚ), (-908767/1048576:ℚ)]

private def mixed_1010011100 : ℚ := (385/16384:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt124 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw104,pw116,pw91] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half false true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1010011101) (main:=2) ![(575753/1048576:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 false check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half true true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 true check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw549 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (29036413/33554432:ℚ) (7951578971283,7951578971298) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (33878147/33554432:ℚ) (10153339492541,10153339492545) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (33230717/33554432:ℚ) (9847523436050,9847523436054) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw549,pw0,![pw550,pw550,pw551,pw552]⟩

private def pw553 := cornerPower qLo qHi (32865323/33554432:ℚ) (9676456285739,9676456285744) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (24476715/33554432:ℚ) (6065481351972,6065481351995) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (30049237/33554432:ℚ) (8395648260854,8395648260867) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (28671019/33554432:ℚ) (7793568232409,7793568232425) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw549,pw108,![pw553,pw554,pw555,pw556]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw116.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100 : Fin 3 → ℚ := ![(349517/1048576:ℚ), (-882685/4194304:ℚ), (-17788011/16777216:ℚ)]

private def mixed_1010100 : ℚ := (178297/524288:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt119 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw103,pw190,pw176] (by decide +kernel) (gx:=gap60Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw557 := cornerPower qLo qHi (15470701/16777216:ℚ) (8794145031585,8794145031596) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (13373549/16777216:ℚ) (6981096394509,6981096394529) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (15986579/16777216:ℚ) (9263439704536,9263439704544) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw549,pw549,![pw557,pw558,pw559,pw557]⟩

private def pw560 := cornerPower qLo qHi (30972173/33554432:ℚ) (8808010690888,8808010690898) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (36136691/33554432:ℚ) (11246914667790,11246914667802) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw560,pw560,pw561,pw560]⟩

private def pw562 := cornerPower qLo qHi (8219145/8388608:ℚ) (9681709965482,9681709965487) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (7170569/8388608:ℚ) (7798418712631,7798418712647) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (8558071/8388608:ℚ) (10322073812735,10322073812740) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw0,pw549,![pw562,pw563,pw564,pw563]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw103.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw103.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(5189/65536:ℚ), (188089/2097152:ℚ), (-13981381/16777216:ℚ)]

private def mixed_10101010 : ℚ := (291/131072:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt129 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw91,pw96,pw95] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw565 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (31900945/33554432:ℚ) (9230301112548,9230301112556) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (25609489/33554432:ℚ) (6516378005801,6516378005823) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (31013615/33554432:ℚ) (8826697525923,8826697525934) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (29803793/33554432:ℚ) (8287217564627,8287217564641) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw549,pw565,![pw566,pw567,pw568,pw569]⟩

private def pw570 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (31908981/33554432:ℚ) (9233986670424,9233986670432) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (27714677/33554432:ℚ) (7385579933079,7385579933097) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (33102731/33554432:ℚ) (9787478137199,9787478137204) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (29811829/33554432:ℚ) (8290759416290,8290759416303) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw570,pw549,![pw571,pw572,pw573,pw574]⟩

private def pw575 := cornerPower qLo qHi (32868139/33554432:ℚ) (9677770423696,9677770423701) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (26576683/33554432:ℚ) (6910730372867,6910730372887) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (32143573/33554432:ℚ) (9341816870514,9341816870521) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (28673835/33554432:ℚ) (7794781502051,7794781502067) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw570,pw565,![pw575,pw576,pw577,pw578]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw103.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw45.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(86387/1048576:ℚ), (83643/1048576:ℚ), (-7063571/8388608:ℚ)]

private def mixed_1010101100 : ℚ := (385/65536:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw56,pw95,pw91] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1010101101) (main:=2) ![(423431/524288:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half true false

private def box_10101100 : RayRectangle := box_1010110.half false false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pw579 := cornerPower qLo qHi (31903277/33554432:ℚ) (9231370583870,9231370583878) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (21417517/33554432:ℚ) (4908658163635,4908658163661) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (26816979/33554432:ℚ) (7010026944470,7010026944489) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (29806125/33554432:ℚ) (8288245331650,8288245331663) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw108,pw540,![pw579,pw580,pw581,pw582]⟩

private def pw583 := cornerPower qLo qHi (31898769/33554432:ℚ) (9229303225149,9229303225157) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (23510161/33554432:ℚ) (5690263087890,5690263087914) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (28918639/33554432:ℚ) (7900521063173,7900521063188) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (29801617/33554432:ℚ) (8286258592884,8286258592898) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw565,pw108,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower qLo qHi (16434445/16777216:ℚ) (9678120902721,9678120902726) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (11191565/16777216:ℚ) (5264019753760,5264019753785) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (13974259/16777216:ℚ) (7484590971902,7484590971919) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (14337293/16777216:ℚ) (7795105081119,7795105081135) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw565,pw540,![pw587,pw588,pw589,pw590]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw116.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(92225/1048576:ℚ), (67509/1048576:ℚ), (-7165221/8388608:ℚ)]

private def mixed_1010110000 : ℚ := (421/32768:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt135 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw281,pw103,pw91] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1010110001) (main:=2) ![(165439/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half false true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10101101) (main:=2) ![(423431/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 false check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half true true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 true check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half true false

private def box_1011000000 : RayRectangle := box_101100000.half false false

private def pw591 := cornerPower qLo qHi (16006627/16777216:ℚ) (9281858703467,9281858703475) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (6569443/16777216:ℚ) (2262647938275,2262647938301) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (9159197/16777216:ℚ) (3831535037114,3831535037142) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (14958051/16777216:ℚ) (8336768162559,8336768162572) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw7,pw492,![pw591,pw592,pw593,pw594]⟩

private def pw595 := cornerPower qLo qHi (15984269/16777216:ℚ) (9261318271355,9261318271363) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (7595661/16777216:ℚ) (2847923404336,2847923404363) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (10230131/16777216:ℚ) (4565503871038,4565503871065) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (14935693/16777216:ℚ) (8317026454999,8317026455013) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw535,pw7,![pw595,pw596,pw597,pw598]⟩

private def pw599 := cornerPower qLo qHi (16484855/16777216:ℚ) (9725214403167,9725214403172) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (7047671/16777216:ℚ) (2529212974352,2529212974378) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (9729545/16777216:ℚ) (4216523256278,4216523256306) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (14387703/16777216:ℚ) (7838589800282,7838589800298) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw535,pw492,![pw599,pw600,pw601,pw602]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw272.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw272 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(27783/262144:ℚ), (1435/65536:ℚ), (-7381851/8388608:ℚ)]

private def mixed_1011000000 : ℚ := (679/16384:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt138 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw32,pw18,pw91] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half false true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1011000001) (main:=2) ![(208817/524288:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 false check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half true true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted (r:=box_101100001) (main:=2) ![⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 true check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10110001) (main:=2) ![(494319/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_101101) (main:=2) ![(165439/262144:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(1:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def pw603 := cornerPower qLo qHi (33001607/33554432:ℚ) (9740131205806,9740131205811) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (814969/33554432:ℚ) (27599778388,27599778392) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (552825/33554432:ℚ) (14919516644,14919516648) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (32739463/33554432:ℚ) (9617788705116,9617788705122) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw3,pw215,![pw603,pw604,pw605,pw606]⟩

private def pw607 := cornerPower qLo qHi (33012425/33554432:ℚ) (9745192217283,9745192217287) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (542007/33554432:ℚ) (14459436563,14459436566) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (804151/33554432:ℚ) (27021365514,27021365518) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (32750281/33554432:ℚ) (9622826165185,9622826165190) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw215,pw3,![pw607,pw608,pw609,pw610]⟩

private def pw611 := cornerPower qLo qHi (33141219/33554432:ℚ) (9805520730269,9805520730273) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (675357/33554432:ℚ) (20490873707,20490873711) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (32616931/33554432:ℚ) (9560799016324,9560799016330) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw215,pw215,![pw611,pw612,pw612,pw613]⟩

private def gap69Cap : ℚ := 4*(pw240.cert.values.hi)

private theorem gap69 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_uniform pw240 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000000 : Fin 3 → ℚ := ![(459/32768:ℚ), (6327/65536:ℚ), (-16105973/16777216:ℚ)]

private def mixed_1100000000000000 : ℚ := (-1297/128:ℚ)

private def form_1100000000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000000 mixed_1100000000000000

private theorem check_1100000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000000) (cross:=mixed_1100000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000000) (ps:=profiles) box_1100000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw95] (by decide +kernel) (gx:=gap69Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def pw614 := cornerPower qLo qHi (33259671/33554432:ℚ) (9861126148601,9861126148605) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (819049/33554432:ℚ) (27819098609,27819098613) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (556905/33554432:ℚ) (15094413393,15094413396) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (32473239/33554432:ℚ) (9494127185723,9494127185730) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw215,pw203,![pw614,pw615,pw616,pw617]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw241.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000001 : Fin 3 → ℚ := ![(415/32768:ℚ), (5705/32768:ℚ), (-16116139/16777216:ℚ)]

private def mixed_1100000000000001 : ℚ := (-1275/128:ℚ)

private def form_1100000000000001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000001 mixed_1100000000000001

private theorem check_1100000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001) (cross:=mixed_1100000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001) (ps:=profiles) box_1100000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt47 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw95] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def pw618 := cornerPower qLo qHi (16635245/16777216:ℚ) (9866210739236,9866210739240) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (273043/16777216:ℚ) (14632288030,14632288034) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (404115/16777216:ℚ) (27238928880,27238928884) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (16242029/16777216:ℚ) (9499141111084,9499141111090) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw203,pw215,![pw618,pw619,pw620,pw621]⟩

private def shift_1100000000000010 : Fin 3 → ℚ := ![(12485/131072:ℚ), (6481/65536:ℚ), (-8058311/8388608:ℚ)]

private def mixed_1100000000000010 : ℚ := (-2671/256:ℚ)

private def form_1100000000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010 mixed_1100000000000010

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010) (cross:=mixed_1100000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010) (ps:=profiles) box_1100000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt143 pt76 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw95] (by decide +kernel) (gx:=gap70Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private def box_11000000000000110 : RayRectangle := box_1100000000000011.half false false

private def pw622 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (16603579/16777216:ℚ) (9836460431694,9836460431698) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (304709/16777216:ℚ) (17411749755,17411749758) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (370245/16777216:ℚ) (23710267732,23710267736) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (16275899/16777216:ℚ) (9530556538564,9530556538570) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw622,pw215,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (16693883/16777216:ℚ) (9921388824375,9921388824378) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (345477/16777216:ℚ) (21245968653,21245968657) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (279941/16777216:ℚ) (15222502127,15222502131) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (16235131/16777216:ℚ) (9492747705059,9492747705066) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw622,pw203,![pw627,pw628,pw629,pw630]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw241.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000110 : Fin 3 → ℚ := ![(61753/65536:ℚ), (34233/32768:ℚ), (-16237985/16777216:ℚ)]

private def mixed_11000000000000110 : ℚ := (-15539/128:ℚ)

private def form_11000000000000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000110 mixed_11000000000000110

private theorem check_11000000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000110) (cross:=mixed_11000000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000110) (ps:=profiles) box_11000000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt144 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw95] (by decide +kernel) (gx:=gap71Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_11000000000000111 : RayRectangle := box_1100000000000011.half false true

private def box_110000000000001110 : RayRectangle := box_11000000000000111.half true false

private def pw631 := cornerPower qLo qHi (33270237/33554432:ℚ) (9866091826126,9866091826130) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (677411/33554432:ℚ) (20589736412,20589736416) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (32483805/33554432:ℚ) (9499023850356,9499023850362) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw622,pw622,![pw631,pw632,pw632,pw633]⟩

private def pw634 := cornerPower qLo qHi (8345317/8388608:ℚ) (9918328559026,9918328559030) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (141595/8388608:ℚ) (15503470620,15503470623) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (174363/8388608:ℚ) (21563522581,21563522584) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (8115941/8388608:ℚ) (9489736922285,9489736922292) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw203,pw622,![pw634,pw635,pw636,pw637]⟩

private def pw638 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw638.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw638 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000001110 : Fin 3 → ℚ := ![(48801/32768:ℚ), (72777/32768:ℚ), (-8199991/8388608:ℚ)]

private def mixed_110000000000001110 : ℚ := (-47699/256:ℚ)

private def form_110000000000001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000001110 mixed_110000000000001110

private theorem check_110000000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001110) (cross:=mixed_110000000000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001110) (ps:=profiles) box_110000000000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt148 pt145 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw95] (by decide +kernel) (gx:=gap72Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_110000000000001111 : RayRectangle := box_11000000000000111.half true true

private def pw639 := cornerPower qLo qHi (16757683/16777216:ℚ) (9981553239501,9981553239504) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (281677/16777216:ℚ) (15372392786,15372392789) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (16233395/16777216:ℚ) (9491138945018,9491138945024) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw203,pw203,![pw639,pw640,pw640,pw641]⟩

private def shift_110000000000001111 : Fin 3 → ℚ := ![(1053/16384:ℚ), (-1143/32768:ℚ), (-7978231/8388608:ℚ)]

private def mixed_110000000000001111 : ℚ := (-16569/256:ℚ)

private def form_110000000000001111 : CornerBilinear := cornerBilinearOf 2 shift_110000000000001111 mixed_110000000000001111

private theorem check_110000000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001111) (cross:=mixed_110000000000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001111) (ps:=profiles) box_110000000000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt147 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap72Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private theorem check_11000000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000111 :=
  adaptiveCornerCheck_split box_11000000000000111 true check_110000000000001110 check_110000000000001111

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_split box_1100000000000011 false check_11000000000000110 check_11000000000000111

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def box_1100000000000100 : RayRectangle := box_110000000000010.half false false

private def pw642 := cornerPower qLo qHi (33186047/33554432:ℚ) (9826550876287,9826550876291) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (892673/33554432:ℚ) (31885478448,31885478452) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (499457/33554432:ℚ) (12702068123,12702068127) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (32530687/33554432:ℚ) (9520761893937,9520761893943) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw240,pw203,![pw642,pw643,pw644,pw645]⟩

private def pw646 := cornerPower qLo qHi (2092827/2097152:ℚ) (9967332712224,9967332712227) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (69861/2097152:ℚ) (45539069269,45539069274) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (12517/2097152:ℚ) (2984268516,2984268519) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (2019099/2097152:ℚ) (9416554617586,9416554617592) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw240,pw89,![pw646,pw647,pw648,pw649]⟩

private def gap73Cap : ℚ := 4*(pw378.cert.values.hi)

private theorem gap73 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_uniform pw378 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000100 : Fin 3 → ℚ := ![(995/16384:ℚ), (-22409/262144:ℚ), (-8024045/8388608:ℚ)]

private def mixed_1100000000000100 : ℚ := (-1829/128:ℚ)

private def form_1100000000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000100 mixed_1100000000000100

private theorem check_1100000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000100) (cross:=mixed_1100000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000100) (ps:=profiles) box_1100000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw189,pw95] (by decide +kernel) (gx:=gap73Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1100000000000101 : RayRectangle := box_110000000000010.half false true

private def box_11000000000001010 : RayRectangle := box_1100000000000101.half true false

private def pw650 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (33398729/33554432:ℚ) (9926552693411,9926552693414) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (942135/33554432:ℚ) (34730731519,34730731523) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (286775/33554432:ℚ) (5271897043,5271897047) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (32481225/33554432:ℚ) (9497828099523,9497828099530) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw240,pw650,![pw651,pw652,pw653,pw654]⟩

private def pw655 := cornerPower qLo qHi (33479829/33554432:ℚ) (9964783775201,9964783775204) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (861035/33554432:ℚ) (30113001755,30113001759) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (336747/33554432:ℚ) (6800452048,6800452051) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (32431253/33554432:ℚ) (9474678572676,9474678572682) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw215,pw650,![pw655,pw656,pw657,pw658]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw379.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw379 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw216.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001010 : Fin 3 → ℚ := ![(429/4096:ℚ), (-37067/65536:ℚ), (-15924795/16777216:ℚ)]

private def mixed_11000000000001010 : ℚ := (-1869/128:ℚ)

private def form_11000000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001010 mixed_11000000000001010

private theorem check_11000000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001010) (cross:=mixed_11000000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001010) (ps:=profiles) box_11000000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt153 pt144 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw95] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_11000000000001011 : RayRectangle := box_1100000000000101.half true true

private def box_110000000000010110 : RayRectangle := box_11000000000001011.half true false

private def pw659 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (16721773/16777216:ℚ) (9947673021975,9947673021979) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (514195/16777216:ℚ) (39903718183,39903718187) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (120979/16777216:ℚ) (4027120486,4027120489) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (16197485/16777216:ℚ) (9457883542702,9457883542708) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw240,pw659,![pw660,pw661,pw662,pw663]⟩

private def pw664 := cornerPower qLo qHi (16763891/16777216:ℚ) (9987414646900,9987414646903) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (472077/16777216:ℚ) (34848771232,34848771237) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (144397/16777216:ℚ) (5330845636,5330845640) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (16174067/16777216:ℚ) (9436219901909,9436219901915) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw215,pw659,![pw664,pw665,pw666,pw667]⟩

private def pw668 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw668.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw668 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000010110 : Fin 3 → ℚ := ![(813/16384:ℚ), (23855/65536:ℚ), (-16290327/16777216:ℚ)]

private def mixed_110000000000010110 : ℚ := (-49/4:ℚ)

private def form_110000000000010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000010110 mixed_110000000000010110

private theorem check_110000000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000010110) (cross:=mixed_110000000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000010110) (ps:=profiles) box_110000000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt155 pt154 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap74Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_110000000000010111 : RayRectangle := box_11000000000001011.half true true

private def box_1100000000000101110 : RayRectangle := box_110000000000010111.half false false

private def pw669 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (8371517/8388608:ℚ) (9967727127824,9967727127827) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (246467/8388608:ℚ) (37320428274,37320428278) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (66243/8388608:ℚ) (4650902552,4650902556) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (8092989/8388608:ℚ) (9447236298316,9447236298322) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw669,pw659,![pw670,pw671,pw672,pw673]⟩

private def pw674 := cornerPower qLo qHi (33529363/33554432:ℚ) (9988161104437,9988161104441) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (1073645/33554432:ℚ) (42722503885,42722503890) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (221677/33554432:ℚ) (3505382210,3505382213) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (32284179/33554432:ℚ) (9406667618854,9406667618861) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw669,pw89,![pw674,pw675,pw676,pw677]⟩

private def pw678 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw379.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw379 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw679 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (1/32:ℚ) pw679.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw679 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000101110 : Fin 3 → ℚ := ![(1509/32768:ℚ), (6767/16384:ℚ), (-8156005/8388608:ℚ)]

private def mixed_1100000000000101110 : ℚ := (-1609/128:ℚ)

private def form_1100000000000101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000101110 mixed_1100000000000101110

private theorem check_1100000000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000101110) (cross:=mixed_1100000000000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000101110) (ps:=profiles) box_1100000000000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt152 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw189,pw125] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_1100000000000101111 : RayRectangle := box_110000000000010111.half false true

private theorem check_1100000000000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000000101111) (main:=2) ![(281/1048576:ℚ), (827/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010111 :=
  adaptiveCornerCheck_split box_110000000000010111 false check_1100000000000101110 check_1100000000000101111

private theorem check_11000000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001011 :=
  adaptiveCornerCheck_split box_11000000000001011 true check_110000000000010110 check_110000000000010111

private theorem check_1100000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000101 :=
  adaptiveCornerCheck_split box_1100000000000101 true check_11000000000001010 check_11000000000001011

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_split box_110000000000010 false check_1100000000000100 check_1100000000000101

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def box_1100000000000110 : RayRectangle := box_110000000000011.half true false

private def box_11000000000001100 : RayRectangle := box_1100000000000110.half false false

private def box_110000000000011000 : RayRectangle := box_11000000000001100.half true false

private def pw680 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (16697047/16777216:ℚ) (9924369362247,9924369362251) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (407849/16777216:ℚ) (27638918730,27638918734) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (211241/16777216:ℚ) (9742348965,9742348969) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (16238295/16777216:ℚ) (9495680058810,9495680058817) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw215,pw680,![pw681,pw682,pw683,pw684]⟩

private def pw685 := cornerPower qLo qHi (33503729/33554432:ℚ) (9976060739338,9976060739342) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (706063/33554432:ℚ) (21987010236,21987010240) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (443919/33554432:ℚ) (10537395475,10537395479) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (32455153/33554432:ℚ) (9485747645352,9485747645358) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw622,pw680,![pw685,pw686,pw687,pw688]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw216.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011000 : Fin 3 → ℚ := ![(-136399/65536:ℚ), (-105807/65536:ℚ), (-15540893/16777216:ℚ)]

private def mixed_110000000000011000 : ℚ := (4615/64:ℚ)

private def form_110000000000011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011000 mixed_110000000000011000

private theorem check_110000000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011000) (cross:=mixed_110000000000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011000) (ps:=profiles) box_110000000000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt159 pt147 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap71Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_110000000000011001 : RayRectangle := box_11000000000001100.half true true

private def box_1100000000000110010 : RayRectangle := box_110000000000011001.half false false

private def pw689 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (16729401/16777216:ℚ) (9954866299079,9954866299083) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (375495/16777216:ℚ) (24245348676,24245348680) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (211655/16777216:ℚ) (9772628807,9772628811) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (16237881/16777216:ℚ) (9495296350027,9495296350033) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw689,pw680,![pw690,pw691,pw692,pw693]⟩

private def pw694 := cornerPower qLo qHi (33519199/33554432:ℚ) (9983362605807,9983362605810) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (821665/33554432:ℚ) (27960058397,27960058401) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (362913/33554432:ℚ) (7656797231,7656797235) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (32405087/33554432:ℚ) (9462565492875,9462565492882) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw689,pw650,![pw694,pw695,pw696,pw697]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw241.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw698 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap81Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw698.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw698 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000110010 : Fin 3 → ℚ := ![(-79315/16384:ℚ), (-121551/65536:ℚ), (-15422611/16777216:ℚ)]

private def mixed_1100000000000110010 : ℚ := (12669/64:ℚ)

private def form_1100000000000110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000110010 mixed_1100000000000110010

private theorem check_1100000000000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000110010) (cross:=mixed_1100000000000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000110010) (ps:=profiles) box_1100000000000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt154 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_1100000000000110011 : RayRectangle := box_110000000000011001.half false true

private def box_11000000000001100110 : RayRectangle := box_1100000000000110011.half true false

private def pw699 := cornerPower qLo qHi (11/512:ℚ) (22723596135,22723596139) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (523333/524288:ℚ) (9971145008493,9971145008496) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (12219/524288:ℚ) (25852016720,25852016724) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (6075/524288:ℚ) (8540339540,8540339544) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (506949/524288:ℚ) (9480922517918,9480922517924) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw689,pw699,![pw700,pw701,pw702,pw703]⟩

private def pw704 := cornerPower qLo qHi (33531139/33554432:ℚ) (9988999654348,9988999654351) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (744189/33554432:ℚ) (23898266154,23898266158) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (416509/33554432:ℚ) (9524946796,9524946799) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (32417027/33554432:ℚ) (9468092192011,9468092192018) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw622,pw699,![pw704,pw705,pw706,pw707]⟩

private def pw708 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap82Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (3/256:ℚ) pw708.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw708 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (11/512:ℚ) pw698.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw698 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001100110 : Fin 3 → ℚ := ![(-83159/32768:ℚ), (-18621/16384:ℚ), (-15756851/16777216:ℚ)]

private def mixed_11000000000001100110 : ℚ := (1775/16:ℚ)

private def form_11000000000001100110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001100110 mixed_11000000000001100110

private theorem check_11000000000001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001100110) (cross:=mixed_11000000000001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001100110) (ps:=profiles) box_11000000000001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt163 pt160 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_11000000000001100111 : RayRectangle := box_1100000000000110011.half true true

private def box_110000000000011001110 : RayRectangle := box_11000000000001100111.half false false

private def pw709 := cornerPower qLo qHi (11/1024:ℚ) (7574532044,7574532048) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (16756161/16777216:ℚ) (9980116406601,9980116406604) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (381503/16777216:ℚ) (24863075404,24863075408) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (201279/16777216:ℚ) (9024259323,9024259327) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (16215489/16777216:ℚ) (9474551236628,9474551236635) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw709,pw699,![pw710,pw711,pw712,pw713]⟩

private def pw714 := cornerPower qLo qHi (1048081/1048576:ℚ) (9992518919885,9992518919888) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (25071/1048576:ℚ) (26921361265,26921361269) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (11759/1048576:ℚ) (8108851335,8108851339) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (1012241/1048576:ℚ) (9456375985928,9456375985935) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw709,pw650,![pw714,pw715,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap84Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (11/1024:ℚ) pw708.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw708 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw719 := cornerPower (2-qHi) (2-qLo) (512/11:ℚ) (49230201534901,49230201536920) (by decide +kernel)

private def gap85Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (3/128:ℚ) pw719.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw719 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011001110 : Fin 3 → ℚ := ![(1587/16384:ℚ), (10711/32768:ℚ), (-16283369/16777216:ℚ)]

private def mixed_110000000000011001110 : ℚ := (-383/32:ℚ)

private def form_110000000000011001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011001110 mixed_110000000000011001110

private theorem check_110000000000011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011001110) (cross:=mixed_110000000000011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011001110) (ps:=profiles) box_110000000000011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt162 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_110000000000011001111 : RayRectangle := box_11000000000001100111.half false true

private theorem check_110000000000011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000011001111) (main:=2) ![(741/1048576:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(919/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000001100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001100111 :=
  adaptiveCornerCheck_split box_11000000000001100111 false check_110000000000011001110 check_110000000000011001111

private theorem check_1100000000000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110011 :=
  adaptiveCornerCheck_split box_1100000000000110011 true check_11000000000001100110 check_11000000000001100111

private theorem check_110000000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011001 :=
  adaptiveCornerCheck_split box_110000000000011001 false check_1100000000000110010 check_1100000000000110011

private theorem check_11000000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001100 :=
  adaptiveCornerCheck_split box_11000000000001100 true check_110000000000011000 check_110000000000011001

private def box_11000000000001101 : RayRectangle := box_1100000000000110.half false true

private def box_110000000000011010 : RayRectangle := box_11000000000001101.half true false

private def box_1100000000000110100 : RayRectangle := box_110000000000011010.half false false

private def pw720 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (8363007/8388608:ℚ) (9951672088747,9951672088750) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (156673/8388608:ℚ) (18200447892,18200447896) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (140289/8388608:ℚ) (15277439363,15277439367) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (8117247/8388608:ℚ) (9492157382227,9492157382233) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw720,pw203,![pw721,pw722,pw723,pw724]⟩

private def pw725 := cornerPower qLo qHi (8385005/8388608:ℚ) (9993193265846,9993193265849) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (167443/8388608:ℚ) (20222946808,20222946812) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (118291/8388608:ℚ) (11658679375,11658679379) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (8106477/8388608:ℚ) (9472203736118,9472203736125) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw720,pw680,![pw725,pw726,pw727,pw728]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw638.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw638 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000110100 : Fin 3 → ℚ := ![(-71689/16384:ℚ), (-218253/65536:ℚ), (-7544911/8388608:ℚ)]

private def mixed_1100000000000110100 : ℚ := (27971/128:ℚ)

private def form_1100000000000110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000110100 mixed_1100000000000110100

private theorem check_1100000000000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000110100) (cross:=mixed_1100000000000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000110100) (ps:=profiles) box_1100000000000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt160 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap86Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_1100000000000110101 : RayRectangle := box_110000000000011010.half false true

private def box_11000000000001101010 : RayRectangle := box_1100000000000110101.half true false

private def pw729 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (33511085/33554432:ℚ) (9979532538043,9979532538046) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (633171/33554432:ℚ) (18499580850,18499580853) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (502099/33554432:ℚ) (12808727502,12808727505) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (32462509/33554432:ℚ) (9489155471305,9489155471311) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw720,pw729,![pw730,pw731,pw732,pw733]⟩

private def pw734 := cornerPower qLo qHi (16772919/16777216:ℚ) (9995940879783,9995940879786) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (299209/16777216:ℚ) (16916260565,16916260569) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (266441/16777216:ℚ) (14075508801,14075508805) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (16215863/16777216:ℚ) (9474897592155,9474897592162) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw203,pw729,![pw734,pw735,pw736,pw737]⟩

private def pw738 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap87Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (1/64:ℚ) pw738.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw738 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap88Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw216.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001101010 : Fin 3 → ℚ := ![(-129625/16384:ℚ), (-14149/2048:ℚ), (-7079115/8388608:ℚ)]

private def mixed_11000000000001101010 : ℚ := (28585/64:ℚ)

private def form_11000000000001101010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001101010 mixed_11000000000001101010

private theorem check_11000000000001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001101010) (cross:=mixed_11000000000001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001101010) (ps:=profiles) box_11000000000001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt169 pt150 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap87Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_11000000000001101011 : RayRectangle := box_1100000000000110101.half true true

private def box_110000000000011010110 : RayRectangle := box_11000000000001101011.half false false

private def box_1100000000000110101100 : RayRectangle := box_110000000000011010110.half true false

private def pw739 := cornerPower qLo qHi (19/1024:ℚ) (18012083763,18012083767) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (2095353/2097152:ℚ) (9986407127126,9986407127129) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (40711/2097152:ℚ) (19349687070,19349687073) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (30471/2097152:ℚ) (12224917562,12224917566) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (2027769/2097152:ℚ) (9480722436204,9480722436210) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw720,pw739,![pw740,pw741,pw742,pw743]⟩

private def pw744 := cornerPower qLo qHi (15/1024:ℚ) (12383630803,12383630807) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (16764279/16777216:ℚ) (9987781027027,9987781027030) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (307849/16777216:ℚ) (17696990073,17696990077) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (258697/16777216:ℚ) (13432636667,13432636671) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (16223607/16777216:ℚ) (9482070238969,9482070238976) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw744,pw729,![pw745,pw746,pw747,pw748]⟩

private def pw749 := cornerPower qLo qHi (33543313/33554432:ℚ) (9994748386762,9994748386765) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (633711/33554432:ℚ) (18524593628,18524593631) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (502639/33554432:ℚ) (12830568172,12830568175) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (32429201/33554432:ℚ) (9473728429468,9473728429475) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw744,pw739,![pw749,pw750,pw751,pw752]⟩

private def gap89Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (15/1024:ℚ) pw738.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw738 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw753 := cornerPower (2-qHi) (2-qLo) (512/9:ℚ) (53505965434068,53505965436376) (by decide +kernel)

private def gap90Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (19/1024:ℚ) pw753.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((19/1024:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw753 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000110101100 : Fin 3 → ℚ := ![(2367/16384:ℚ), (4509/16384:ℚ), (-16275497/16777216:ℚ)]

private def mixed_1100000000000110101100 : ℚ := (-12:ℚ)

private def form_1100000000000110101100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000110101100 mixed_1100000000000110101100

private theorem check_1100000000000110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000110101100) (cross:=mixed_1100000000000110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000110101100) (ps:=profiles) box_1100000000000110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt171 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap89Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_1100000000000110101101 : RayRectangle := box_110000000000011010110.half true true

private def box_11000000000001101011010 : RayRectangle := box_1100000000000110101101.half false false

private def pw754 := cornerPower qLo qHi (29/2048:ℚ) (11735786114,11735786117) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (33534505/33554432:ℚ) (9990589004348,9990589004351) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (642519/33554432:ℚ) (18934337343,18934337347) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (495063/33554432:ℚ) (12525409404,12525409408) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (32436777/33554432:ℚ) (9477236540359,9477236540366) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw754,pw739,![pw755,pw756,pw757,pw758]⟩

private def pw759 := cornerPower qLo qHi (8387243/8388608:ℚ) (9997421060983,9997421060986) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (165205/8388608:ℚ) (19796217702,19796217706) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (120149/8388608:ℚ) (11950253278,11950253282) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (8104619/8388608:ℚ) (9468762975478,9468762975485) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw754,pw680,![pw759,pw760,pw761,pw762]⟩

private def pw763 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap91Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (29/2048:ℚ) pw738.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((29/2048:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw738 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw764 := cornerPower (2-qHi) (2-qLo) (1024/19:ℚ) (52318666886042,52318666888269) (by decide +kernel)

private def gap92Cap : ℚ := cornerBlendUpper qHi (19/1024:ℚ) (5/256:ℚ) pw764.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((19/1024:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw764 (B:=(19/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001101011010 : Fin 3 → ℚ := ![(285/2048:ℚ), (73/256:ℚ), (-4069477/4194304:ℚ)]

private def mixed_11000000000001101011010 : ℚ := (-95/8:ℚ)

private def form_11000000000001101011010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001101011010 mixed_11000000000001101011010

private theorem check_11000000000001101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001101011010) (cross:=mixed_11000000000001101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001101011010) (ps:=profiles) box_11000000000001101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt168 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private def box_11000000000001101011011 : RayRectangle := box_1100000000000110101101.half false true

private theorem check_11000000000001101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101011011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000001101011011) (main:=2) ![(577/524288:ℚ), (889/524288:ℚ), (1:ℚ)] ![(327/262144:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110101101 :=
  adaptiveCornerCheck_split box_1100000000000110101101 false check_11000000000001101011010 check_11000000000001101011011

private theorem check_110000000000011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011010110 :=
  adaptiveCornerCheck_split box_110000000000011010110 true check_1100000000000110101100 check_1100000000000110101101

private def box_110000000000011010111 : RayRectangle := box_11000000000001101011.half false true

private def box_1100000000000110101110 : RayRectangle := box_110000000000011010111.half true false

private def box_11000000000001101011100 : RayRectangle := box_1100000000000110101110.half false false

private def pw765 := cornerPower qLo qHi (31/2048:ℚ) (13044233302,13044233306) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (16768611/16777216:ℚ) (9991871979113,9991871979116) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (303517/16777216:ℚ) (17303915951,17303915955) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (262557/16777216:ℚ) (13751690139,13751690142) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (16219747/16777216:ℚ) (9478494779801,9478494779807) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw765,pw729,![pw766,pw767,pw768,pw769]⟩

private def pw770 := cornerPower qLo qHi (33552073/33554432:ℚ) (9998885735970,9998885735973) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (624951/33554432:ℚ) (18120373707,18120373710) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (510263/33554432:ℚ) (13140388563,13140388566) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (32421577/33554432:ℚ) (9470198575838,9470198575845) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw765,pw739,![pw770,pw771,pw772,pw773]⟩

private def pw774 := cornerPower (2-qHi) (2-qLo) (1024/15:ℚ) (57711902464583,57711902467185) (by decide +kernel)

private def gap93Cap : ℚ := cornerBlendUpper qHi (15/1024:ℚ) (31/2048:ℚ) pw774.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((15/1024:ℚ):ℝ) ((31/2048:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw774 (B:=(15/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001101011100 : Fin 3 → ℚ := ![(157/1024:ℚ), (4509/16384:ℚ), (-2034709/2097152:ℚ)]

private def mixed_11000000000001101011100 : ℚ := (-12:ℚ)

private def form_11000000000001101011100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001101011100 mixed_11000000000001101011100

private theorem check_11000000000001101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001101011100) (cross:=mixed_11000000000001101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001101011100) (ps:=profiles) box_11000000000001101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt173 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap93Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_11000000000001101011101 : RayRectangle := box_1100000000000110101110.half false true

private theorem check_11000000000001101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000001101011101) (main:=2) ![(321/262144:ℚ), (1631/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (951/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110101110 :=
  adaptiveCornerCheck_split box_1100000000000110101110 false check_11000000000001101011100 check_11000000000001101011101

private def box_1100000000000110101111 : RayRectangle := box_110000000000011010111.half true true

private theorem check_1100000000000110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000000110101111) (main:=2) ![(609/524288:ℚ), (889/524288:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011010111 :=
  adaptiveCornerCheck_split box_110000000000011010111 true check_1100000000000110101110 check_1100000000000110101111

private theorem check_11000000000001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101011 :=
  adaptiveCornerCheck_split box_11000000000001101011 false check_110000000000011010110 check_110000000000011010111

private theorem check_1100000000000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110101 :=
  adaptiveCornerCheck_split box_1100000000000110101 true check_11000000000001101010 check_11000000000001101011

private theorem check_110000000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011010 :=
  adaptiveCornerCheck_split box_110000000000011010 false check_1100000000000110100 check_1100000000000110101

private def box_110000000000011011 : RayRectangle := box_11000000000001101.half true true

private def box_1100000000000110110 : RayRectangle := box_110000000000011011.half false false

private def box_11000000000001101100 : RayRectangle := box_1100000000000110110.half true false

private def box_110000000000011011000 : RayRectangle := box_11000000000001101100.half false false

private def pw775 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (33521971/33554432:ℚ) (9984671202852,9984671202855) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (687821/33554432:ℚ) (21093482615,21093482619) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (458445/33554432:ℚ) (11089108018,11089108022) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (32440627/33554432:ℚ) (9479019488956,9479019488962) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw775,pw680,![pw776,pw777,pw778,pw779]⟩

private def pw780 := cornerPower qLo qHi (33549763/33554432:ℚ) (9997794661301,9997794661304) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (725565/33554432:ℚ) (22957301394,22957301398) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (430653/33554432:ℚ) (10042674973,10042674976) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (32402883/33554432:ℚ) (9461545451827,9461545451833) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw775,pw699,![pw780,pw781,pw782,pw783]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw638.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw638 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011011000 : Fin 3 → ℚ := ![(981/8192:ℚ), (4971/16384:ℚ), (-16279349/16777216:ℚ)]

private def mixed_110000000000011011000 : ℚ := (-191/16:ℚ)

private def form_110000000000011011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011011000 mixed_110000000000011011000

private theorem check_110000000000011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011011000) (cross:=mixed_110000000000011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011011000) (ps:=profiles) box_110000000000011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt164 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap94Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_110000000000011011001 : RayRectangle := box_11000000000001101100.half false true

private theorem check_110000000000011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011011001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000011011001) (main:=2) ![⟨(10479102518,10479102521),
    (777503760933,777503760972),
    (811950084490,811950084530)⟩,⟨(21108406672,21108406676),
    (1000325106974,1000325107019),
    (1057680111100,1057680111146)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9471290722908,9471290722914),
    (9792823357690,9792823357696),
    (9810206444774,9810206444780)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101100 :=
  adaptiveCornerCheck_split box_11000000000001101100 false check_110000000000011011000 check_110000000000011011001

private def box_11000000000001101101 : RayRectangle := box_1100000000000110110.half true true

private theorem check_11000000000001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000001101101) (main:=2) ![(213/262144:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(1173/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110110 :=
  adaptiveCornerCheck_split box_1100000000000110110 true check_11000000000001101100 check_11000000000001101101

private def box_1100000000000110111 : RayRectangle := box_110000000000011011.half false true

private theorem check_1100000000000110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000000110111) (main:=2) ![(1091/1048576:ℚ), (965/524288:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011011 :=
  adaptiveCornerCheck_split box_110000000000011011 false check_1100000000000110110 check_1100000000000110111

private theorem check_11000000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101 :=
  adaptiveCornerCheck_split box_11000000000001101 true check_110000000000011010 check_110000000000011011

private theorem check_1100000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110 :=
  adaptiveCornerCheck_split box_1100000000000110 false check_11000000000001100 check_11000000000001101

private def box_1100000000000111 : RayRectangle := box_110000000000011.half true true

private def box_11000000000001110 : RayRectangle := box_1100000000000111.half false false

private def box_110000000000011100 : RayRectangle := box_11000000000001110.half true false

private def box_1100000000000111000 : RayRectangle := box_110000000000011100.half false false

private def box_11000000000001110000 : RayRectangle := box_1100000000000111000.half true false

private def pw784 := cornerPower qLo qHi (13/512:ℚ) (29611959643,29611959648) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (33504187/33554432:ℚ) (9976276887797,9976276887800) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (902213/33554432:ℚ) (32427256353,32427256357) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (312389/33554432:ℚ) (6037474666,6037474669) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (32390075/33554432:ℚ) (9455618539223,9455618539230) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw215,pw784,![pw785,pw786,pw787,pw788]⟩

private def pw789 := cornerPower qLo qHi (33544329/33554432:ℚ) (9995228211304,9995228211307) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (862071/33554432:ℚ) (30170448413,30170448418) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (337783/33554432:ℚ) (6833641741,6833641744) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (32364681/33554432:ℚ) (9443871498139,9443871498146) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw689,pw784,![pw789,pw790,pw791,pw792]⟩

private def gap95Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (13/512:ℚ) pw668.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw668 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001110000 : Fin 3 → ℚ := ![(1331/16384:ℚ), (5749/16384:ℚ), (-16289893/16777216:ℚ)]

private def mixed_11000000000001110000 : ℚ := (-193/16:ℚ)

private def form_11000000000001110000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001110000 mixed_11000000000001110000

private theorem check_11000000000001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001110000) (cross:=mixed_11000000000001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001110000) (ps:=profiles) box_11000000000001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt180 pt162 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap80Cap) (gy:=gap95Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) hp (by decide +kernel) hx hy)

private def box_11000000000001110001 : RayRectangle := box_1100000000000111000.half true true

private theorem check_11000000000001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000001110001) (main:=2) ![(445/1048576:ℚ), (1469/524288:ℚ), (1:ℚ)] ![(689/1048576:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111000 :=
  adaptiveCornerCheck_split box_1100000000000111000 true check_11000000000001110000 check_11000000000001110001

private def box_1100000000000111001 : RayRectangle := box_110000000000011100.half false true

private theorem check_1100000000000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000000111001) (main:=2) ![(159/262144:ℚ), (323/131072:ℚ), (1:ℚ)] ![(919/1048576:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011100 :=
  adaptiveCornerCheck_split box_110000000000011100 false check_1100000000000111000 check_1100000000000111001

private def box_110000000000011101 : RayRectangle := box_11000000000001110.half true true

private theorem check_110000000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000011101) (main:=2) ![(445/1048576:ℚ), (827/262144:ℚ), (1:ℚ)] ![(919/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001110 :=
  adaptiveCornerCheck_split box_11000000000001110 true check_110000000000011100 check_110000000000011101

private def box_11000000000001111 : RayRectangle := box_1100000000000111.half false true

private theorem check_11000000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000001111) (main:=2) ![(213/262144:ℚ), (323/131072:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111 :=
  adaptiveCornerCheck_split box_1100000000000111 false check_11000000000001110 check_11000000000001111

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_split box_110000000000011 true check_1100000000000110 check_1100000000000111

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def box_1100000000001000 : RayRectangle := box_110000000000100.half true false

private def box_11000000000010000 : RayRectangle := box_1100000000001000.half false false

private def pw793 := cornerPower qLo qHi (16601063/16777216:ℚ) (9834098063887,9834098063891) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (241689/16777216:ℚ) (12060079782,12060079785) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (438297/16777216:ℚ) (30979998606,30979998610) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (16273383/16777216:ℚ) (9528221558013,9528221558019) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw203,pw240,![pw793,pw794,pw795,pw796]⟩

private def pw797 := cornerPower qLo qHi (33238489/33554432:ℚ) (9851174074308,9851174074312) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (315943/33554432:ℚ) (6146703291,6146703294) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (1102375/33554432:ℚ) (44548601779,44548601784) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (32452057/33554432:ℚ) (9484313491539,9484313491545) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw650,pw3,![pw797,pw798,pw799,pw800]⟩

private def pw801 := cornerPower qLo qHi (33368211/33554432:ℚ) (9912180353645,9912180353648) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (317293/33554432:ℚ) (6188383354,6188383358) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (972653/33554432:ℚ) (36530650686,36530650690) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (32450707/33554432:ℚ) (9483688158829,9483688158835) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw650,pw240,![pw801,pw802,pw803,pw804]⟩

private def shift_11000000000010000 : Fin 3 → ℚ := ![(23595/131072:ℚ), (55819/32768:ℚ), (-8069421/8388608:ℚ)]

private def mixed_11000000000010000 : ℚ := (-3663/32:ℚ)

private def form_11000000000010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010000 mixed_11000000000010000

private theorem check_11000000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010000) (cross:=mixed_11000000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010000) (ps:=profiles) box_11000000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt182 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw95] (by decide +kernel) (gx:=gap75Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_11000000000010001 : RayRectangle := box_1100000000001000.half false true

private def box_110000000000100010 : RayRectangle := box_11000000000010001.half true false

private def pw805 := cornerPower qLo qHi (33301433/33554432:ℚ) (9880758317590,9880758317594) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (318535/33554432:ℚ) (6226820751,6226820754) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (1039431/33554432:ℚ) (40584867800,40584867805) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (32449465/33554432:ℚ) (9483112866176,9483112866183) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw650,pw378,![pw805,pw806,pw807,pw808]⟩

private def pw809 := cornerPower qLo qHi (33474591/33554432:ℚ) (9962312908822,9962312908825) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (145377/33554432:ℚ) (1796100899,1796100902) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (1128417/33554432:ℚ) (46228097116,46228097121) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (32360479/33554432:ℚ) (9441928209617,9441928209624) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw89,pw378,![pw809,pw810,pw811,pw812]⟩

private def gap96Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw668.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw668 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap97Cap : ℚ := 4*(pw678.cert.values.hi)

private theorem gap97 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_uniform pw678 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000100010 : Fin 3 → ℚ := ![(-30169/65536:ℚ), (-21233/8192:ℚ), (-15887043/16777216:ℚ)]

private def mixed_110000000000100010 : ℚ := (4563/64:ℚ)

private def form_110000000000100010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000100010 mixed_110000000000100010

private theorem check_110000000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100010) (cross:=mixed_110000000000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100010) (ps:=profiles) box_110000000000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt185 pt77 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw125] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_110000000000100011 : RayRectangle := box_11000000000010001.half true true

private def pw813 := cornerPower qLo qHi (1047443/1048576:ℚ) (9982879687174,9982879687177) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (5229/1048576:ℚ) (2244548606,2244548609) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (33901/1048576:ℚ) (43430202342,43430202346) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (1010579/1048576:ℚ) (9431778984770,9431778984776) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw89,pw240,![pw813,pw814,pw815,pw816]⟩

private def pw817 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap98Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw817.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw817 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000100011 : Fin 3 → ℚ := ![(-65279/131072:ℚ), (-103589/32768:ℚ), (-7934193/8388608:ℚ)]

private def mixed_110000000000100011 : ℚ := (23193/256:ℚ)

private def form_110000000000100011 : CornerBilinear := cornerBilinearOf 2 shift_110000000000100011 mixed_110000000000100011

private theorem check_110000000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100011) (cross:=mixed_110000000000100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100011) (ps:=profiles) box_110000000000100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt184 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw125] (by decide +kernel) (gx:=gap96Cap) (gy:=gap98Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) hp (by decide +kernel) hx hy)

private theorem check_11000000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010001 :=
  adaptiveCornerCheck_split box_11000000000010001 true check_110000000000100010 check_110000000000100011

private theorem check_1100000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000 :=
  adaptiveCornerCheck_split box_1100000000001000 false check_11000000000010000 check_11000000000010001

private def box_1100000000001001 : RayRectangle := box_110000000000100.half true true

private def box_11000000000010010 : RayRectangle := box_1100000000001001.half false false

private def pw818 := cornerPower qLo qHi (33500765/33554432:ℚ) (9974661951362,9974661951365) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (315811/33554432:ℚ) (6142633488,6142633491) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (840099/33554432:ℚ) (28960780715,28960780719) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (32452189/33554432:ℚ) (9484374635998,9484374636005) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw650,pw215,![pw818,pw819,pw820,pw821]⟩

private def shift_11000000000010010 : Fin 3 → ℚ := ![(29177/131072:ℚ), (7847/4096:ℚ), (-4038189/4194304:ℚ)]

private def mixed_11000000000010010 : ℚ := (-32095/256:ℚ)

private def form_11000000000010010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010010 mixed_11000000000010010

private theorem check_11000000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010010) (cross:=mixed_11000000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010010) (ps:=profiles) box_11000000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt145 pt184 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw95] (by decide +kernel) (gx:=gap75Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_11000000000010011 : RayRectangle := box_1100000000001001.half false true

private def box_110000000000100110 : RayRectangle := box_11000000000010011.half false false

private def box_1100000000001001100 : RayRectangle := box_110000000000100110.half true false

private def pw822 := cornerPower qLo qHi (33435077/33554432:ℚ) (9943680676293,9943680676297) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (315963/33554432:ℚ) (6147320014,6147320018) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (905787/33554432:ℚ) (32631090661,32631090665) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (32452037/33554432:ℚ) (9484304227240,9484304227246) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw650,pw669,![pw822,pw823,pw824,pw825]⟩

private def pw826 := cornerPower qLo qHi (33473071/33554432:ℚ) (9961595937622,9961595937626) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (212433/33554432:ℚ) (3276541755,3276541758) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (998865/33554432:ℚ) (38103241750,38103241755) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (32424495/33554432:ℚ) (9471549530149,9471549530155) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw659,pw240,![pw826,pw827,pw828,pw829]⟩

private def pw830 := cornerPower qLo qHi (33513647/33554432:ℚ) (9980741825468,9980741825472) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (237393/33554432:ℚ) (3907362382,3907362386) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (958289/33554432:ℚ) (35679296892,35679296897) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (32399535/33554432:ℚ) (9459996029737,9459996029744) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw659,pw669,![pw830,pw831,pw832,pw833]⟩

private def shift_1100000000001001100 : Fin 3 → ℚ := ![(-359/256:ℚ), (-95919/16384:ℚ), (-15512623/16777216:ℚ)]

private def mixed_1100000000001001100 : ℚ := (13145/64:ℚ)

private def form_1100000000001001100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001001100 mixed_1100000000001001100

private theorem check_1100000000001001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001001100) (cross:=mixed_1100000000001001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001001100) (ps:=profiles) box_1100000000001001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt189 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_1100000000001001101 : RayRectangle := box_110000000000100110.half true true

private def box_11000000000010011010 : RayRectangle := box_1100000000001001101.half false false

private def pw834 := cornerPower qLo qHi (1046523/1048576:ℚ) (9968985899385,9968985899388) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (8197/1048576:ℚ) (4576897836,4576897839) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (28677/1048576:ℚ) (33311845353,33311845357) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (1013755/1048576:ℚ) (9478803213010,9478803213016) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw784,pw669,![pw834,pw835,pw836,pw837]⟩

private def pw838 := cornerPower qLo qHi (8381863/8388608:ℚ) (9987258842421,9987258842424) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (72281/8388608:ℚ) (5340503609,5340503612) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (219737/8388608:ℚ) (31111960699,31111960704) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (8103335/8388608:ℚ) (9466385453544,9466385453551) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw784,pw215,![pw838,pw839,pw840,pw841]⟩

private def pw842 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap99Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (1/128:ℚ) pw842.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw842 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010011010 : Fin 3 → ℚ := ![(-101807/32768:ℚ), (-44573/4096:ℚ), (-14845897/16777216:ℚ)]

private def mixed_11000000000010011010 : ℚ := (6743/16:ℚ)

private def form_11000000000010011010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010011010 mixed_11000000000010011010

private theorem check_11000000000010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010011010) (cross:=mixed_11000000000010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010011010) (ps:=profiles) box_11000000000010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt189 pt188 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap95Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_11000000000010011011 : RayRectangle := box_1100000000001001101.half false true

private def box_110000000000100110110 : RayRectangle := box_11000000000010011011.half true false

private def pw843 := cornerPower qLo qHi (7/1024:ℚ) (3700293352,3700293355) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (2094263/2097152:ℚ) (9978174632200,9978174632203) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (17225/2097152:ℚ) (4950022561,4950022564) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (56137/2097152:ℚ) (32198492527,32198492531) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (2026679/2097152:ℚ) (9472646364760,9472646364767) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw784,pw843,![pw844,pw845,pw846,pw847]⟩

private def pw848 := cornerPower qLo qHi (4191697/4194304:ℚ) (9990150341979,9990150341982) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (31279/4194304:ℚ) (4247560862,4247560865) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (117295/4194304:ℚ) (34510425077,34510425081) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (4048337/4194304:ℚ) (9454055132694,9454055132700) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw659,pw843,![pw848,pw849,pw850,pw851]⟩

private def pw852 := cornerPower (2-qHi) (2-qLo) (512/13:ℚ) (45932529876748,45932529878550) (by decide +kernel)

private def gap100Cap : ℚ := cornerBlendUpper qHi (13/512:ℚ) (7/256:ℚ) pw852.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((13/512:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw852 (B:=(13/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap101Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (7/1024:ℚ) pw842.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((7/1024:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw842 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000100110110 : Fin 3 → ℚ := ![(10599/32768:ℚ), (2853/16384:ℚ), (-16306491/16777216:ℚ)]

private def mixed_110000000000100110110 : ℚ := (-457/32:ℚ)

private def form_110000000000100110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000100110110 mixed_110000000000100110110

private theorem check_110000000000100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100110110) (cross:=mixed_110000000000100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100110110) (ps:=profiles) box_110000000000100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt194 pt191 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap100Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

private def box_110000000000100110111 : RayRectangle := box_11000000000010011011.half true true

private def box_1100000000001001101110 : RayRectangle := box_110000000000100110111.half false false

private def pw853 := cornerPower qLo qHi (27/1024:ℚ) (31437307556,31437307560) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (33521003/33554432:ℚ) (9984214225262,9984214225265) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (262805/33554432:ℚ) (4590761100,4590761103) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (918165/33554432:ℚ) (33340675115,33340675119) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (32406891/33554432:ℚ) (9463400438710,9463400438717) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw853,pw843,![pw854,pw855,pw856,pw857]⟩

private def pw858 := cornerPower qLo qHi (33540471/33554432:ℚ) (9993406245545,9993406245549) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (276105/33554432:ℚ) (4964406272,4964406275) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (898697/33554432:ℚ) (32227190296,32227190300) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (32393591/33554432:ℚ) (9457245434641,9457245434648) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw853,pw215,![pw858,pw859,pw860,pw861]⟩

private def gap102Cap : ℚ := cornerBlendUpper qHi (13/512:ℚ) (27/1024:ℚ) pw852.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((13/512:ℚ):ℝ) ((27/1024:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw852 (B:=(13/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw862 := cornerPower (2-qHi) (2-qLo) (1024/7:ℚ) (79184465382731,79184465386943) (by decide +kernel)

private def gap103Cap : ℚ := cornerBlendUpper qHi (7/1024:ℚ) (1/128:ℚ) pw862.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((7/1024:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw862 (B:=(7/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001001101110 : Fin 3 → ℚ := ![(5157/16384:ℚ), (741/4096:ℚ), (-8152191/8388608:ℚ)]

private def mixed_1100000000001001101110 : ℚ := (-14:ℚ)

private def form_1100000000001001101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001001101110 mixed_1100000000001001101110

private theorem check_1100000000001001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001001101110) (cross:=mixed_1100000000001001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001001101110) (ps:=profiles) box_1100000000001001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt194 pt193 pt196 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap102Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private def box_1100000000001001101111 : RayRectangle := box_110000000000100110111.half false true

private theorem check_1100000000001001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001001101111) (main:=2) ![(3121/1048576:ℚ), (359/1048576:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100110111 :=
  adaptiveCornerCheck_split box_110000000000100110111 false check_1100000000001001101110 check_1100000000001001101111

private theorem check_11000000000010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011011 :=
  adaptiveCornerCheck_split box_11000000000010011011 true check_110000000000100110110 check_110000000000100110111

private theorem check_1100000000001001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001101 :=
  adaptiveCornerCheck_split box_1100000000001001101 false check_11000000000010011010 check_11000000000010011011

private theorem check_110000000000100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100110 :=
  adaptiveCornerCheck_split box_110000000000100110 true check_1100000000001001100 check_1100000000001001101

private def box_110000000000100111 : RayRectangle := box_11000000000010011.half false true

private def box_1100000000001001110 : RayRectangle := box_110000000000100111.half true false

private def box_11000000000010011100 : RayRectangle := box_1100000000001001110.half false false

private def pw863 := cornerPower qLo qHi (15/512:ℚ) (37150892412,37150892417) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (8374027/8388608:ℚ) (9972464339287,9972464339290) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (47349/8388608:ℚ) (2731514160,2731514163) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (260341/8388608:ℚ) (40704557124,40704557128) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (8095499/8388608:ℚ) (9451880680316,9451880680322) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw863,pw240,![pw864,pw865,pw866,pw867]⟩

private def pw868 := cornerPower qLo qHi (33537645/33554432:ℚ) (9992071726329,9992071726332) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (213395/33554432:ℚ) (3300090202,3300090205) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (999827/33554432:ℚ) (38161421452,38161421457) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (32357997/33554432:ℚ) (9440780434571,9440780434578) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw863,pw669,![pw868,pw869,pw870,pw871]⟩

private def gap104Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (15/512:ℚ) pw679.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((15/512:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw679 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010011100 : Fin 3 → ℚ := ![(11653/32768:ℚ), (2823/16384:ℚ), (-16319093/16777216:ℚ)]

private def mixed_11000000000010011100 : ℚ := (-961/64:ℚ)

private def form_11000000000010011100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010011100 mixed_11000000000010011100

private theorem check_11000000000010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010011100) (cross:=mixed_11000000000010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010011100) (ps:=profiles) box_11000000000010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt191 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap104Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_11000000000010011101 : RayRectangle := box_1100000000001001110.half false true

private theorem check_11000000000010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010011101) (main:=2) ![(1847/524288:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (307/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001110 :=
  adaptiveCornerCheck_split box_1100000000001001110 false check_11000000000010011100 check_11000000000010011101

private def box_1100000000001001111 : RayRectangle := box_110000000000100111.half true true

private theorem check_1100000000001001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001001111) (main:=2) ![(827/262144:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100111 :=
  adaptiveCornerCheck_split box_110000000000100111 true check_1100000000001001110 check_1100000000001001111

private theorem check_11000000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011 :=
  adaptiveCornerCheck_split box_11000000000010011 false check_110000000000100110 check_110000000000100111

private theorem check_1100000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001 :=
  adaptiveCornerCheck_split box_1100000000001001 false check_11000000000010010 check_11000000000010011

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_split box_110000000000100 true check_1100000000001000 check_1100000000001001

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def box_1100000000001010 : RayRectangle := box_110000000000101.half false false

private def box_11000000000010100 : RayRectangle := box_1100000000001010.half true false

private def box_110000000000101000 : RayRectangle := box_11000000000010100.half false false

private def pw872 := cornerPower qLo qHi (65185/65536:ℚ) (9915245098410,9915245098414) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (863/65536:ℚ) (10459885664,10459885668) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (1631/65536:ℚ) (28686594072,28686594077) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (63393/65536:ℚ) (9486703329097,9486703329104) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw680,pw215,![pw872,pw873,pw874,pw875]⟩

private def pw876 := cornerPower qLo qHi (4188627/4194304:ℚ) (9978555990596,9978555990599) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (54829/4194304:ℚ) (10339178943,10339178947) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (87597/4194304:ℚ) (21726636098,21726636102) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (4057555/4194304:ℚ) (9488196916683,9488196916690) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw680,pw622,![pw876,pw877,pw878,pw879]⟩

private def shift_110000000000101000 : Fin 3 → ℚ := ![(4171/32768:ℚ), (24415/32768:ℚ), (-8021471/8388608:ℚ)]

private def mixed_110000000000101000 : ℚ := (-11759/128:ℚ)

private def form_110000000000101000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101000 mixed_110000000000101000

private theorem check_110000000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101000) (cross:=mixed_110000000000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101000) (ps:=profiles) box_110000000000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt149 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap79Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_110000000000101001 : RayRectangle := box_11000000000010100.half false true

private def box_1100000000001010010 : RayRectangle := box_110000000000101001.half true false

private def pw880 := cornerPower qLo qHi (33441801/33554432:ℚ) (9946850368423,9946850368426) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (440311/33554432:ℚ) (10401976265,10401976268) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (767991/33554432:ℚ) (25121027700,25121027704) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (32458761/33554432:ℚ) (9487419072865,9487419072872) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw680,pw689,![pw880,pw881,pw882,pw883]⟩

private def pw884 := cornerPower qLo qHi (8384429/8388608:ℚ) (9992105253784,9992105253787) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (86099/8388608:ℚ) (7046899578,7046899582) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (200787/8388608:ℚ) (26967966760,26967966764) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (8105901/8388608:ℚ) (9471137013939,9471137013945) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw650,pw689,![pw884,pw885,pw886,pw887]⟩

private def shift_1100000000001010010 : Fin 3 → ℚ := ![(-181029/65536:ℚ), (-184963/32768:ℚ), (-15096355/16777216:ℚ)]

private def mixed_1100000000001010010 : ℚ := (15065/64:ℚ)

private def form_1100000000001010010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010010 mixed_1100000000001010010

private theorem check_1100000000001010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010010) (cross:=mixed_1100000000001010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010010) (ps:=profiles) box_1100000000001010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt200 pt202 pt188 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap81Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_1100000000001010011 : RayRectangle := box_110000000000101001.half true true

private def box_11000000000010100110 : RayRectangle := box_1100000000001010011.half false false

private def pw888 := cornerPower qLo qHi (16752755/16777216:ℚ) (9976901273948,9976901273952) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (188301/16777216:ℚ) (8119578713,8119578717) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (384909/16777216:ℚ) (25215812956,25215812960) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (16228467/16777216:ℚ) (9486572690638,9486572690644) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw699,pw689,![pw888,pw889,pw890,pw891]⟩

private def pw892 := cornerPower qLo qHi (4193073/4194304:ℚ) (9995348641042,9995348641045) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (50383/4194304:ℚ) (9042244397,9042244400) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (91343/4194304:ℚ) (23217565485,23217565489) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (4053809/4194304:ℚ) (9474316939951,9474316939957) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw699,pw622,![pw892,pw893,pw894,pw895]⟩

private def shift_11000000000010100110 : Fin 3 → ℚ := ![(-85823/16384:ℚ), (-315857/32768:ℚ), (-7142185/8388608:ℚ)]

private def mixed_11000000000010100110 : ℚ := (28141/64:ℚ)

private def form_11000000000010100110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010100110 mixed_11000000000010100110

private theorem check_11000000000010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010100110) (cross:=mixed_11000000000010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010100110) (ps:=profiles) box_11000000000010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt202 pt201 pt204 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap83Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_11000000000010100111 : RayRectangle := box_1100000000001010011.half false true

private def box_110000000000101001110 : RayRectangle := box_11000000000010100111.half true false

private def box_1100000000001010011100 : RayRectangle := box_110000000000101001110.half false false

private def pw896 := cornerPower qLo qHi (8381765/8388608:ℚ) (9987073766751,9987073766754) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (96955/8388608:ℚ) (8506245887,8506245890) (by decide +kernel)

private def pw898 := cornerPower qLo qHi (187067/8388608:ℚ) (24106212355,24106212359) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (8111429/8388608:ℚ) (9481376412769,9481376412776) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw699,pw709,![pw896,pw897,pw898,pw899]⟩

private def pw900 := cornerPower qLo qHi (23/1024:ℚ) (24382319006,24382319010) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (33523625/33554432:ℚ) (9985452048126,9985452048129) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (358487/33554432:ℚ) (7509321528,7509321531) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (784471/33554432:ℚ) (25980766853,25980766857) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (32442281/33554432:ℚ) (9479785500209,9479785500215) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw900,pw689,![pw901,pw902,pw903,pw904]⟩

private def pw905 := cornerPower qLo qHi (16770783/16777216:ℚ) (9993923354006,9993923354009) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (186657/16777216:ℚ) (8007508575,8007508578) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (383265/16777216:ℚ) (25045325464,25045325468) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (16213727/16777216:ℚ) (9472919538966,9472919538972) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw900,pw709,![pw905,pw906,pw907,pw908]⟩

private def gap105Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (23/1024:ℚ) pw719.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((23/1024:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw719 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001010011100 : Fin 3 → ℚ := ![(-37821/16384:ℚ), (-21141/4096:ℚ), (-3830071/4194304:ℚ)]

private def mixed_1100000000001010011100 : ℚ := (3609/16:ℚ)

private def form_1100000000001010011100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010011100 mixed_1100000000001010011100

private theorem check_1100000000001010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010011100) (cross:=mixed_1100000000001010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010011100) (ps:=profiles) box_1100000000001010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt204 pt206 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap105Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_1100000000001010011101 : RayRectangle := box_110000000000101001110.half false true

private def box_11000000000010100111010 : RayRectangle := box_1100000000001010011101.half true false

private def pw909 := cornerPower qLo qHi (21/2048:ℚ) (7036135556,7036135560) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (16766311/16777216:ℚ) (9989699882316,9989699882319) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (182937/16777216:ℚ) (7756048485,7756048488) (by decide +kernel)

private def pw912 := cornerPower qLo qHi (387737/16777216:ℚ) (25510082029,25510082033) (by decide +kernel)

private def pw913 := cornerPower qLo qHi (16217447/16777216:ℚ) (9476364561486,9476364561493) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw900,pw909,![pw910,pw911,pw912,pw913]⟩

private def pw914 := cornerPower qLo qHi (16773409/16777216:ℚ) (9996403722902,9996403722905) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (175839/16777216:ℚ) (7284517633,7284517637) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (397023/16777216:ℚ) (26485170119,26485170123) (by decide +kernel)

private def pw917 := cornerPower qLo qHi (16208161/16777216:ℚ) (9467765833727,9467765833733) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw650,pw909,![pw914,pw915,pw916,pw917]⟩

private def pw918 := cornerPower (2-qHi) (2-qLo) (1024/23:ℚ) (48330273223334,48330273225293) (by decide +kernel)

private def gap106Cap : ℚ := cornerBlendUpper qHi (23/1024:ℚ) (3/128:ℚ) pw918.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((23/1024:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw918 (B:=(23/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap107Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (21/2048:ℚ) pw708.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((21/2048:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw708 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010100111010 : Fin 3 → ℚ := ![(4393/16384:ℚ), (805/4096:ℚ), (-4072669/4194304:ℚ)]

private def mixed_11000000000010100111010 : ℚ := (-105/8:ℚ)

private def form_11000000000010100111010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010100111010 mixed_11000000000010100111010

private theorem check_11000000000010100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010100111010) (cross:=mixed_11000000000010100111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010100111010) (ps:=profiles) box_11000000000010100111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt207 pt209 pt203 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap106Cap) (gy:=gap107Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) hp (by decide +kernel) hx hy)

private def box_11000000000010100111011 : RayRectangle := box_1100000000001010011101.half true true

private def box_110000000000101001110110 : RayRectangle := box_11000000000010100111011.half false false

private def pw919 := cornerPower qLo qHi (47/2048:ℚ) (25227754753,25227754757) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (16769873/16777216:ℚ) (9993063873232,9993063873235) (by decide +kernel)

private def pw921 := cornerPower qLo qHi (179375/16777216:ℚ) (7518055166,7518055170) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (392367/16777216:ℚ) (25994573633,25994573637) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (16212817/16777216:ℚ) (9472076875342,9472076875348) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw919,pw909,![pw920,pw921,pw922,pw923]⟩

private def pw924 := cornerPower qLo qHi (33548743/33554432:ℚ) (9997312902055,9997312902058) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (366137/33554432:ℚ) (7764886912,7764886915) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (775737/33554432:ℚ) (25523795975,25523795979) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (32418247/33554432:ℚ) (9468656963674,9468656963680) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw919,pw709,![pw924,pw925,pw926,pw927]⟩

private def gap108Cap : ℚ := cornerBlendUpper qHi (23/1024:ℚ) (47/2048:ℚ) pw918.cert.values.hi

private theorem gap108 : MomentBlendGap criticalQ ((23/1024:ℚ):ℝ) ((47/2048:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_separated pw918 (B:=(23/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw928 := cornerPower (2-qHi) (2-qLo) (2048/21:ℚ) (66919935408291,66919935411562) (by decide +kernel)

private def gap109Cap : ℚ := cornerBlendUpper qHi (21/2048:ℚ) (11/1024:ℚ) pw928.cert.values.hi

private theorem gap109 : MomentBlendGap criticalQ ((21/2048:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_separated pw928 (B:=(21/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101001110110 : Fin 3 → ℚ := ![(2181/8192:ℚ), (843/4096:ℚ), (-4072769/4194304:ℚ)]

private def mixed_110000000000101001110110 : ℚ := (-53/4:ℚ)

private def form_110000000000101001110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101001110110 mixed_110000000000101001110110

private theorem check_110000000000101001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101001110110) (cross:=mixed_110000000000101001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101001110110) (ps:=profiles) box_110000000000101001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt209 pt208 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap108Cap) (gy:=gap109Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) hp (by decide +kernel) hx hy)

private def box_110000000000101001110111 : RayRectangle := box_11000000000010100111011.half false true

private theorem check_110000000000101001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101001110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000101001110111) (main:=2) ![(2499/1048576:ℚ), (43/65536:ℚ), (1:ℚ)] ![(43/16384:ℚ), (801/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100111011 :=
  adaptiveCornerCheck_split box_11000000000010100111011 false check_110000000000101001110110 check_110000000000101001110111

private theorem check_1100000000001010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010011101 :=
  adaptiveCornerCheck_split box_1100000000001010011101 true check_11000000000010100111010 check_11000000000010100111011

private theorem check_110000000000101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101001110 :=
  adaptiveCornerCheck_split box_110000000000101001110 false check_1100000000001010011100 check_1100000000001010011101

private def box_110000000000101001111 : RayRectangle := box_11000000000010100111.half true true

private def box_1100000000001010011110 : RayRectangle := box_110000000000101001111.half false false

private def box_11000000000010100111100 : RayRectangle := box_1100000000001010011110.half true false

private def pw929 := cornerPower qLo qHi (23/2048:ℚ) (8127439668,8127439671) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (4191981/4194304:ℚ) (9991223164989,9991223164992) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (49427/4194304:ℚ) (8771820065,8771820068) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (92435/4194304:ℚ) (23659030660,23659030664) (by decide +kernel)

private def pw933 := cornerPower qLo qHi (4054765/4194304:ℚ) (9477858474343,9477858474350) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw699,pw929,![pw930,pw931,pw932,pw933]⟩

private def pw934 := cornerPower qLo qHi (16775229/16777216:ℚ) (9998122923733,9998122923736) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (190403/16777216:ℚ) (8263705945,8263705948) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (378819/16777216:ℚ) (24586404844,24586404848) (by decide +kernel)

private def pw937 := cornerPower qLo qHi (16209981/16777216:ℚ) (9469450905518,9469450905524) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw900,pw929,![pw934,pw935,pw936,pw937]⟩

private def pw938 := cornerPower (2-qHi) (2-qLo) (1024/11:ℚ) (65640268713180,65640268716355) (by decide +kernel)

private def gap110Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (23/2048:ℚ) pw938.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((23/2048:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw938 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010100111100 : Fin 3 → ℚ := ![(2083/8192:ℚ), (423/2048:ℚ), (-508991/524288:ℚ)]

private def mixed_11000000000010100111100 : ℚ := (-13:ℚ)

private def form_11000000000010100111100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010100111100 mixed_11000000000010100111100

private theorem check_11000000000010100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010100111100) (cross:=mixed_11000000000010100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010100111100) (ps:=profiles) box_11000000000010100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt206 pt213 pt208 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap105Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private def box_11000000000010100111101 : RayRectangle := box_1100000000001010011110.half true true

private theorem check_11000000000010100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100111101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000010100111101) (main:=2) ![⟨(23547566829,23547566833),
    (1057680111100,1057680111146),
    (1085543246226,1085543246273)⟩,⟨(8409251583,8409251587),
    (723695497483,723695497521),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9475083737029,9475083737036),
    (9798620151028,9798620151035),
    (9807310781868,9807310781875)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010011110 :=
  adaptiveCornerCheck_split box_1100000000001010011110 true check_11000000000010100111100 check_11000000000010100111101

private def box_1100000000001010011111 : RayRectangle := box_110000000000101001111.half false true

private theorem check_1100000000001010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001010011111) (main:=2) ![(1207/524288:ℚ), (741/1048576:ℚ), (1:ℚ)] ![(43/16384:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101001111 :=
  adaptiveCornerCheck_split box_110000000000101001111 false check_1100000000001010011110 check_1100000000001010011111

private theorem check_11000000000010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100111 :=
  adaptiveCornerCheck_split box_11000000000010100111 true check_110000000000101001110 check_110000000000101001111

private theorem check_1100000000001010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010011 :=
  adaptiveCornerCheck_split box_1100000000001010011 false check_11000000000010100110 check_11000000000010100111

private theorem check_110000000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101001 :=
  adaptiveCornerCheck_split box_110000000000101001 true check_1100000000001010010 check_1100000000001010011

private theorem check_11000000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100 :=
  adaptiveCornerCheck_split box_11000000000010100 false check_110000000000101000 check_110000000000101001

private def box_11000000000010101 : RayRectangle := box_1100000000001010.half true true

private def box_110000000000101010 : RayRectangle := box_11000000000010101.half false false

private def box_1100000000001010100 : RayRectangle := box_110000000000101010.half true false

private def box_11000000000010101000 : RayRectangle := box_1100000000001010100.half false false

private def pw939 := cornerPower qLo qHi (33448615/33554432:ℚ) (9950062866880,9950062866883) (by decide +kernel)

private def pw940 := cornerPower qLo qHi (564569/33554432:ℚ) (15424973823,15424973826) (by decide +kernel)

private def pw941 := cornerPower qLo qHi (630105/33554432:ℚ) (18357800487,18357800491) (by decide +kernel)

private def pw942 := cornerPower qLo qHi (32465575/33554432:ℚ) (9490575995443,9490575995449) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw203,pw720,![pw939,pw940,pw941,pw942]⟩

private def pw943 := cornerPower qLo qHi (16722601/16777216:ℚ) (9948453741060,9948453741064) (by decide +kernel)

private def pw944 := cornerPower qLo qHi (251223/16777216:ℚ) (12822760577,12822760581) (by decide +kernel)

private def pw945 := cornerPower qLo qHi (349527/16777216:ℚ) (21642078417,21642078421) (by decide +kernel)

private def pw946 := cornerPower qLo qHi (16231081/16777216:ℚ) (9488994705904,9488994705910) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw729,pw622,![pw943,pw944,pw945,pw946]⟩

private def pw947 := cornerPower qLo qHi (8378139/8388608:ℚ) (9980226856882,9980226856885) (by decide +kernel)

private def pw948 := cornerPower qLo qHi (125157/8388608:ℚ) (12749301591,12749301595) (by decide +kernel)

private def pw949 := cornerPower qLo qHi (157925/8388608:ℚ) (18431507481,18431507485) (by decide +kernel)

private def pw950 := cornerPower qLo qHi (8115995/8388608:ℚ) (9489836998043,9489836998050) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw729,pw720,![pw947,pw948,pw949,pw950]⟩

private def shift_11000000000010101000 : Fin 3 → ℚ := ![(-7781/8192:ℚ), (-34523/32768:ℚ), (-7844417/8388608:ℚ)]

private def mixed_11000000000010101000 : ℚ := (-7/64:ℚ)

private def form_11000000000010101000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010101000 mixed_11000000000010101000

private theorem check_11000000000010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010101000) (cross:=mixed_11000000000010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010101000) (ps:=profiles) box_11000000000010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt215 pt216 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap88Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_11000000000010101001 : RayRectangle := box_1100000000001010100.half false true

private def pw951 := cornerPower qLo qHi (16774087/16777216:ℚ) (9997044159690,9997044159693) (by decide +kernel)

private def pw952 := cornerPower qLo qHi (232505/16777216:ℚ) (11341848445,11341848448) (by decide +kernel)

private def pw953 := cornerPower qLo qHi (330809/16777216:ℚ) (19834120761,19834120765) (by decide +kernel)

private def pw954 := cornerPower qLo qHi (16217031/16777216:ℚ) (9475979288697,9475979288704) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw680,pw720,![pw951,pw952,pw953,pw954]⟩

private def gap111Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (5/256:ℚ) pw753.cert.values.hi

private theorem gap111 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap111Cap:ℝ) :=
  momentBlendGap_rational_separated pw753 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010101001 : Fin 3 → ℚ := ![(-100111/16384:ℚ), (-144175/16384:ℚ), (-1770869/2097152:ℚ)]

private def mixed_11000000000010101001 : ℚ := (7049/16:ℚ)

private def form_11000000000010101001 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010101001 mixed_11000000000010101001

private theorem check_11000000000010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010101001) (cross:=mixed_11000000000010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010101001) (ps:=profiles) box_11000000000010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt216 pt217 pt201 pt218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap111Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private theorem check_1100000000001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010100 :=
  adaptiveCornerCheck_split box_1100000000001010100 false check_11000000000010101000 check_11000000000010101001

private def box_1100000000001010101 : RayRectangle := box_110000000000101010.half true true

private def box_11000000000010101010 : RayRectangle := box_1100000000001010101.half false false

private def pw955 := cornerPower qLo qHi (16774285/16777216:ℚ) (9997231192759,9997231192762) (by decide +kernel)

private def pw956 := cornerPower qLo qHi (265075/16777216:ℚ) (13961305000,13961305004) (by decide +kernel)

private def pw957 := cornerPower qLo qHi (297843/16777216:ℚ) (16794019045,16794019049) (by decide +kernel)

private def pw958 := cornerPower qLo qHi (16217229/16777216:ℚ) (9476162663006,9476162663012) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw729,pw203,![pw955,pw956,pw957,pw958]⟩

private def shift_11000000000010101010 : Fin 3 → ℚ := ![(-61583/8192:ℚ), (-279879/32768:ℚ), (-6985671/8388608:ℚ)]

private def mixed_11000000000010101010 : ℚ := (30737/64:ℚ)

private def form_11000000000010101010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010101010 mixed_11000000000010101010

private theorem check_11000000000010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010101010) (cross:=mixed_11000000000010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010101010) (ps:=profiles) box_11000000000010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt215 pt150 pt217 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap88Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_11000000000010101011 : RayRectangle := box_1100000000001010101.half false true

private def box_110000000000101010110 : RayRectangle := box_11000000000010101011.half true false

private def box_1100000000001010101100 : RayRectangle := box_110000000000101010110.half false false

private def pw959 := cornerPower qLo qHi (33532653/33554432:ℚ) (9989714519776,9989714519779) (by decide +kernel)

private def pw960 := cornerPower qLo qHi (513299/33554432:ℚ) (13264522172,13264522175) (by decide +kernel)

private def pw961 := cornerPower qLo qHi (611603/33554432:ℚ) (17510799311,17510799315) (by decide +kernel)

private def pw962 := cornerPower qLo qHi (32451309/33554432:ℚ) (9483967009017,9483967009023) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw729,pw744,![pw959,pw960,pw961,pw962]⟩

private def pw963 := cornerPower qLo qHi (33532455/33554432:ℚ) (9989621029036,9989621029040) (by decide +kernel)

private def pw964 := cornerPower qLo qHi (480729/33554432:ℚ) (11955495347,11955495351) (by decide +kernel)

private def pw965 := cornerPower qLo qHi (644569/33554432:ℚ) (19030176259,19030176263) (by decide +kernel)

private def pw966 := cornerPower qLo qHi (32451111/33554432:ℚ) (9483875293837,9483875293843) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw739,pw720,![pw963,pw964,pw965,pw966]⟩

private def pw967 := cornerPower qLo qHi (33548767/33554432:ℚ) (9997324237469,9997324237472) (by decide +kernel)

private def pw968 := cornerPower qLo qHi (497185/33554432:ℚ) (12610609411,12610609415) (by decide +kernel)

private def pw969 := cornerPower qLo qHi (628257/33554432:ℚ) (18272538425,18272538429) (by decide +kernel)

private def pw970 := cornerPower qLo qHi (32434655/33554432:ℚ) (9476253887581,9476253887588) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw739,pw744,![pw967,pw968,pw969,pw970]⟩

private def shift_1100000000001010101100 : Fin 3 → ℚ := ![(-56505/16384:ℚ), (-71843/16384:ℚ), (-3785495/4194304:ℚ)]

private def mixed_1100000000001010101100 : ℚ := (3785/16:ℚ)

private def form_1100000000001010101100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010101100 mixed_1100000000001010101100

private theorem check_1100000000001010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010101100) (cross:=mixed_1100000000001010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010101100) (ps:=profiles) box_1100000000001010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt217 pt220 pt221 pt222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap90Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_1100000000001010101101 : RayRectangle := box_110000000000101010110.half false true

private def box_11000000000010101011010 : RayRectangle := box_1100000000001010101101.half true false

private def box_110000000000101010110100 : RayRectangle := box_11000000000010101011010.half false false

private def pw971 := cornerPower qLo qHi (8385159/8388608:ℚ) (9993484165366,9993484165370) (by decide +kernel)

private def pw972 := cornerPower qLo qHi (122233/8388608:ℚ) (12280444929,12280444933) (by decide +kernel)

private def pw973 := cornerPower qLo qHi (159097/8388608:ℚ) (18648776228,18648776232) (by decide +kernel)

private def pw974 := cornerPower qLo qHi (8110727/8388608:ℚ) (9480075886504,9480075886510) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw739,pw754,![pw971,pw972,pw973,pw974]⟩

private def pw975 := cornerPower qLo qHi (39/2048:ℚ) (18769121099,18769121103) (by decide +kernel)

private def pw976 := cornerPower qLo qHi (33540339/33554432:ℚ) (9993343909850,9993343909853) (by decide +kernel)

private def pw977 := cornerPower qLo qHi (472845/33554432:ℚ) (11646223860,11646223864) (by decide +kernel)

private def pw978 := cornerPower qLo qHi (653069/33554432:ℚ) (19429458622,19429458626) (by decide +kernel)

private def pw979 := cornerPower qLo qHi (32442611/33554432:ℚ) (9479938334692,9479938334698) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw975,pw720,![pw976,pw977,pw978,pw979]⟩

private def pw980 := cornerPower qLo qHi (33548569/33554432:ℚ) (9997230720451,9997230720454) (by decide +kernel)

private def pw981 := cornerPower qLo qHi (480999/33554432:ℚ) (11966139751,11966139754) (by decide +kernel)

private def pw982 := cornerPower qLo qHi (644839/33554432:ℚ) (19042812252,19042812256) (by decide +kernel)

private def pw983 := cornerPower qLo qHi (32434457/33554432:ℚ) (9476162199938,9476162199944) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw975,pw754,![pw980,pw981,pw982,pw983]⟩

private def gap112Cap : ℚ := cornerBlendUpper qHi (19/1024:ℚ) (39/2048:ℚ) pw764.cert.values.hi

private theorem gap112 : MomentBlendGap criticalQ ((19/1024:ℚ):ℝ) ((39/2048:ℚ):ℝ) (gap112Cap:ℝ) :=
  momentBlendGap_rational_separated pw764 (B:=(19/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101010110100 : Fin 3 → ℚ := ![(105/512:ℚ), (1873/8192:ℚ), (-16278715/16777216:ℚ)]

private def mixed_110000000000101010110100 : ℚ := (-49/4:ℚ)

private def form_110000000000101010110100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101010110100 mixed_110000000000101010110100

private theorem check_110000000000101010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101010110100) (cross:=mixed_110000000000101010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101010110100) (ps:=profiles) box_110000000000101010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt221 pt223 pt224 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap112Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_110000000000101010110101 : RayRectangle := box_11000000000010101011010.half false true

private theorem check_110000000000101010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010110101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000101010110101) (main:=2) ![(927/524288:ℚ), (1091/1048576:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (155/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101011010 :=
  adaptiveCornerCheck_split box_11000000000010101011010 false check_110000000000101010110100 check_110000000000101010110101

private def box_11000000000010101011011 : RayRectangle := box_1100000000001010101101.half true true

private theorem check_11000000000010101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101011011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010101011011) (main:=2) ![(889/524288:ℚ), (577/524288:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (327/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010101101 :=
  adaptiveCornerCheck_split box_1100000000001010101101 true check_11000000000010101011010 check_11000000000010101011011

private theorem check_110000000000101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010110 :=
  adaptiveCornerCheck_split box_110000000000101010110 false check_1100000000001010101100 check_1100000000001010101101

private def box_110000000000101010111 : RayRectangle := box_11000000000010101011.half true true

private def box_1100000000001010101110 : RayRectangle := box_110000000000101010111.half false false

private def box_11000000000010101011100 : RayRectangle := box_1100000000001010101110.half true false

private def box_110000000000101010111000 : RayRectangle := box_11000000000010101011100.half false false

private def pw984 := cornerPower qLo qHi (130425/8388608:ℚ) (13610254901,13610254905) (by decide +kernel)

private def pw985 := cornerPower qLo qHi (150905/8388608:ℚ) (17149923881,17149923885) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw729,pw765,![pw971,pw984,pw985,pw974]⟩

private def pw986 := cornerPower qLo qHi (37/2048:ℚ) (17266611770,17266611774) (by decide +kernel)

private def pw987 := cornerPower qLo qHi (16770367/16777216:ℚ) (9993530445124,9993530445127) (by decide +kernel)

private def pw988 := cornerPower qLo qHi (252609/16777216:ℚ) (12935066859,12935066862) (by decide +kernel)

private def pw989 := cornerPower qLo qHi (309953/16777216:ℚ) (17889074805,17889074808) (by decide +kernel)

private def pw990 := cornerPower qLo qHi (16221503/16777216:ℚ) (9480121274132,9480121274139) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw986,pw744,![pw987,pw988,pw989,pw990]⟩

private def pw991 := cornerPower qLo qHi (513569/33554432:ℚ) (13275582570,13275582573) (by decide +kernel)

private def pw992 := cornerPower qLo qHi (611873/33554432:ℚ) (17523053235,17523053239) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw986,pw765,![pw967,pw991,pw992,pw970]⟩

private def gap113Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (37/2048:ℚ) pw753.cert.values.hi

private theorem gap113 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((37/2048:ℚ):ℝ) (gap113Cap:ℝ) :=
  momentBlendGap_rational_separated pw753 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101010111000 : Fin 3 → ℚ := ![(1611/8192:ℚ), (2009/8192:ℚ), (-16279031/16777216:ℚ)]

private def mixed_110000000000101010111000 : ℚ := (-25/2:ℚ)

private def form_110000000000101010111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101010111000 mixed_110000000000101010111000

private theorem check_110000000000101010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101010111000) (cross:=mixed_110000000000101010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101010111000) (ps:=profiles) box_110000000000101010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt220 pt226 pt227 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap113Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap113) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_110000000000101010111001 : RayRectangle := box_11000000000010101011100.half false true

private theorem check_110000000000101010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000101010111001) (main:=2) ![(213/131072:ℚ), (609/524288:ℚ), (1:ℚ)] ![(951/524288:ℚ), (689/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101011100 :=
  adaptiveCornerCheck_split box_11000000000010101011100 false check_110000000000101010111000 check_110000000000101010111001

private def box_11000000000010101011101 : RayRectangle := box_1100000000001010101110.half true true

private theorem check_11000000000010101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010101011101) (main:=2) ![(1631/1048576:ℚ), (321/262144:ℚ), (1:ℚ)] ![(951/524288:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010101110 :=
  adaptiveCornerCheck_split box_1100000000001010101110 true check_11000000000010101011100 check_11000000000010101011101

private def box_1100000000001010101111 : RayRectangle := box_110000000000101010111.half false true

private theorem check_1100000000001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001010101111) (main:=2) ![(889/524288:ℚ), (609/524288:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010111 :=
  adaptiveCornerCheck_split box_110000000000101010111 false check_1100000000001010101110 check_1100000000001010101111

private theorem check_11000000000010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101011 :=
  adaptiveCornerCheck_split box_11000000000010101011 true check_110000000000101010110 check_110000000000101010111

private theorem check_1100000000001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010101 :=
  adaptiveCornerCheck_split box_1100000000001010101 false check_11000000000010101010 check_11000000000010101011

private theorem check_110000000000101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010 :=
  adaptiveCornerCheck_split box_110000000000101010 true check_1100000000001010100 check_1100000000001010101

private def box_110000000000101011 : RayRectangle := box_11000000000010101.half false true

private def box_1100000000001010110 : RayRectangle := box_110000000000101011.half true false

private def box_11000000000010101100 : RayRectangle := box_1100000000001010110.half false false

private def box_110000000000101011000 : RayRectangle := box_11000000000010101100.half true false

private def box_1100000000001010110000 : RayRectangle := box_110000000000101011000.half false false

private def pw993 := cornerPower qLo qHi (33531463/33554432:ℚ) (9989152635851,9989152635854) (by decide +kernel)

private def pw994 := cornerPower qLo qHi (448953/33554432:ℚ) (10727414704,10727414707) (by decide +kernel)

private def pw995 := cornerPower qLo qHi (678329/33554432:ℚ) (20633978161,20633978165) (by decide +kernel)

private def pw996 := cornerPower qLo qHi (32450119/33554432:ℚ) (9483415796451,9483415796457) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw680,pw775,![pw993,pw994,pw995,pw996]⟩

private def pw997 := cornerPower qLo qHi (21/1024:ℚ) (21108406672,21108406676) (by decide +kernel)

private def pw998 := cornerPower qLo qHi (8382417/8388608:ℚ) (9988305110316,9988305110320) (by decide +kernel)

private def pw999 := cornerPower qLo qHi (104495/8388608:ℚ) (9578319351,9578319354) (by decide +kernel)

private def pw1000 := cornerPower qLo qHi (178223/8388608:ℚ) (22325015933,22325015937) (by decide +kernel)

private def pw1001 := cornerPower qLo qHi (8112081/8388608:ℚ) (9482584367933,9482584367939) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw997,pw622,![pw998,pw999,pw1000,pw1001]⟩

private def pw1002 := cornerPower qLo qHi (33546783/33554432:ℚ) (9996387192655,9996387192658) (by decide +kernel)

private def pw1003 := cornerPower qLo qHi (433633/33554432:ℚ) (10153040750,10153040753) (by decide +kernel)

private def pw1004 := cornerPower qLo qHi (695777/33554432:ℚ) (21481499907,21481499911) (by decide +kernel)

private def pw1005 := cornerPower qLo qHi (32432671/33554432:ℚ) (9475335173666,9475335173673) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw997,pw775,![pw1002,pw1003,pw1004,pw1005]⟩

private def gap114Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (21/1024:ℚ) pw698.cert.values.hi

private theorem gap114 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((21/1024:ℚ):ℝ) (gap114Cap:ℝ) :=
  momentBlendGap_rational_separated pw698 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001010110000 : Fin 3 → ℚ := ![(-17063/4096:ℚ), (-112703/16384:ℚ), (-3692429/4194304:ℚ)]

private def mixed_1100000000001010110000 : ℚ := (1333/4:ℚ)

private def form_1100000000001010110000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010110000 mixed_1100000000001010110000

private theorem check_1100000000001010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010110000) (cross:=mixed_1100000000001010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010110000) (ps:=profiles) box_1100000000001010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt201 pt229 pt230 pt231 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap114Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap114) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_1100000000001010110001 : RayRectangle := box_110000000000101011000.half false true

private def box_11000000000010101100010 : RayRectangle := box_1100000000001010110001.half true false

private def pw1006 := cornerPower qLo qHi (25/2048:ℚ) (9275742631,9275742635) (by decide +kernel)

private def pw1007 := cornerPower qLo qHi (33538251/33554432:ℚ) (9992357891576,9992357891579) (by decide +kernel)

private def pw1008 := cornerPower qLo qHi (425781/33554432:ℚ) (9863198910,9863198913) (by decide +kernel)

private def pw1009 := cornerPower qLo qHi (704309/33554432:ℚ) (21900502383,21900502387) (by decide +kernel)

private def pw1010 := cornerPower qLo qHi (32440523/33554432:ℚ) (9478971324562,9478971324568) (by decide +kernel)

private def pt232 : CornerPoint qLo qHi := ⟨pw997,pw1006,![pw1007,pw1008,pw1009,pw1010]⟩

private def pw1011 := cornerPower qLo qHi (33553269/33554432:ℚ) (9999450655965,9999450655968) (by decide +kernel)

private def pw1012 := cornerPower qLo qHi (410763/33554432:ℚ) (9317520648,9317520652) (by decide +kernel)

private def pw1013 := cornerPower qLo qHi (722059/33554432:ℚ) (22781727160,22781727164) (by decide +kernel)

private def pw1014 := cornerPower qLo qHi (32422773/33554432:ℚ) (9470752282575,9470752282581) (by decide +kernel)

private def pt233 : CornerPoint qLo qHi := ⟨pw699,pw1006,![pw1011,pw1012,pw1013,pw1014]⟩

private def pw1015 := cornerPower (2-qHi) (2-qLo) (1024/21:ℚ) (50189951556235,50189951558318) (by decide +kernel)

private def gap115Cap : ℚ := cornerBlendUpper qHi (21/1024:ℚ) (11/512:ℚ) pw1015.cert.values.hi

private theorem gap115 : MomentBlendGap criticalQ ((21/1024:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap115Cap:ℝ) :=
  momentBlendGap_rational_separated pw1015 (B:=(21/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap116Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (25/2048:ℚ) pw638.cert.values.hi

private theorem gap116 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((25/2048:ℚ):ℝ) (gap116Cap:ℝ) :=
  momentBlendGap_rational_separated pw638 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010101100010 : Fin 3 → ℚ := ![(979/4096:ℚ), (1751/8192:ℚ), (-2035579/2097152:ℚ)]

private def mixed_11000000000010101100010 : ℚ := (-51/4:ℚ)

private def form_11000000000010101100010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010101100010 mixed_11000000000010101100010

private theorem check_11000000000010101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010101100010) (cross:=mixed_11000000000010101100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010101100010) (ps:=profiles) box_11000000000010101100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt230 pt232 pt205 pt233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap115Cap) (gy:=gap116Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) hp (by decide +kernel) hx hy)

private def box_11000000000010101100011 : RayRectangle := box_1100000000001010110001.half true true

private theorem check_11000000000010101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101100011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010101100011) (main:=2) ![(2087/1048576:ℚ), (455/524288:ℚ), (1:ℚ)] ![(1199/524288:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010110001 :=
  adaptiveCornerCheck_split box_1100000000001010110001 true check_11000000000010101100010 check_11000000000010101100011

private theorem check_110000000000101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011000 :=
  adaptiveCornerCheck_split box_110000000000101011000 false check_1100000000001010110000 check_1100000000001010110001

private def box_110000000000101011001 : RayRectangle := box_11000000000010101100.half true true

private def box_1100000000001010110010 : RayRectangle := box_110000000000101011001.half false false

private def box_11000000000010101100100 : RayRectangle := box_1100000000001010110010.half true false

private def box_110000000000101011001000 : RayRectangle := box_11000000000010101100100.half false false

private def pw1016 := cornerPower qLo qHi (27/2048:ℚ) (10479102518,10479102521) (by decide +kernel)

private def pw1017 := cornerPower qLo qHi (8384961/8388608:ℚ) (9993110152271,9993110152274) (by decide +kernel)

private def pw1018 := cornerPower qLo qHi (114239/8388608:ℚ) (11032077132,11032077136) (by decide +kernel)

private def pw1019 := cornerPower qLo qHi (167487/8388608:ℚ) (20231370113,20231370117) (by decide +kernel)

private def pw1020 := cornerPower qLo qHi (8110529/8388608:ℚ) (9479709083308,9479709083315) (by decide +kernel)

private def pt234 : CornerPoint qLo qHi := ⟨pw680,pw1016,![pw1017,pw1018,pw1019,pw1020]⟩

private def pw1021 := cornerPower qLo qHi (41/2048:ℚ) (20317400086,20317400090) (by decide +kernel)

private def pw1022 := cornerPower qLo qHi (8384787/8388608:ℚ) (9992781478361,9992781478364) (by decide +kernel)

private def pw1023 := cornerPower qLo qHi (110317/8388608:ℚ) (10437832374,10437832377) (by decide +kernel)

private def pw1024 := cornerPower qLo qHi (171757/8388608:ℚ) (21054950882,21054950886) (by decide +kernel)

private def pw1025 := cornerPower qLo qHi (8110355/8388608:ℚ) (9479386745430,9479386745436) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw1021,pw775,![pw1022,pw1023,pw1024,pw1025]⟩

private def pw1026 := cornerPower qLo qHi (33547579/33554432:ℚ) (9996763140208,9996763140211) (by decide +kernel)

private def pw1027 := cornerPower qLo qHi (449221/33554432:ℚ) (10737566054,10737566057) (by decide +kernel)

private def pw1028 := cornerPower qLo qHi (678597/33554432:ℚ) (20646900661,20646900665) (by decide +kernel)

private def pw1029 := cornerPower qLo qHi (32433467/33554432:ℚ) (9475703766631,9475703766637) (by decide +kernel)

private def pt236 : CornerPoint qLo qHi := ⟨pw1021,pw1016,![pw1026,pw1027,pw1028,pw1029]⟩

private def gap117Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (41/2048:ℚ) pw698.cert.values.hi

private theorem gap117 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((41/2048:ℚ):ℝ) (gap117Cap:ℝ) :=
  momentBlendGap_rational_separated pw698 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1030 := cornerPower (2-qHi) (2-qLo) (1024/13:ℚ) (61243373168978,61243373171832) (by decide +kernel)

private def gap118Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (27/2048:ℚ) pw1030.cert.values.hi

private theorem gap118 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap118Cap:ℝ) :=
  momentBlendGap_rational_separated pw1030 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101011001000 : Fin 3 → ℚ := ![(1807/8192:ℚ), (1811/8192:ℚ), (-16280941/16777216:ℚ)]

private def mixed_110000000000101011001000 : ℚ := (-25/2:ℚ)

private def form_110000000000101011001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101011001000 mixed_110000000000101011001000

private theorem check_110000000000101011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101011001000) (cross:=mixed_110000000000101011001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101011001000) (ps:=profiles) box_110000000000101011001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt229 pt234 pt235 pt236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap117Cap) (gy:=gap118Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) hp (by decide +kernel) hx hy)

private def box_110000000000101011001001 : RayRectangle := box_11000000000010101100100.half false true

private theorem check_110000000000101011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000101011001001) (main:=2) ![(251/131072:ℚ), (969/1048576:ℚ), (1:ℚ)] ![(557/262144:ℚ), (1107/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010101100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101100100 :=
  adaptiveCornerCheck_split box_11000000000010101100100 false check_110000000000101011001000 check_110000000000101011001001

private def box_11000000000010101100101 : RayRectangle := box_1100000000001010110010.half true true

private theorem check_11000000000010101100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101100101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010101100101) (main:=2) ![(965/524288:ℚ), (1029/1048576:ℚ), (1:ℚ)] ![(557/262144:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010110010 :=
  adaptiveCornerCheck_split box_1100000000001010110010 true check_11000000000010101100100 check_11000000000010101100101

private def box_1100000000001010110011 : RayRectangle := box_110000000000101011001.half false true

private theorem check_1100000000001010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010110011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001010110011) (main:=2) ![(2087/1048576:ℚ), (969/1048576:ℚ), (1:ℚ)] ![(1199/524288:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011001 :=
  adaptiveCornerCheck_split box_110000000000101011001 false check_1100000000001010110010 check_1100000000001010110011

private theorem check_11000000000010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101100 :=
  adaptiveCornerCheck_split box_11000000000010101100 true check_110000000000101011000 check_110000000000101011001

private def box_11000000000010101101 : RayRectangle := box_1100000000001010110.half false true

private theorem check_11000000000010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010101101) (main:=2) ![(2249/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(43/16384:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010110 :=
  adaptiveCornerCheck_split box_1100000000001010110 false check_11000000000010101100 check_11000000000010101101

private def box_1100000000001010111 : RayRectangle := box_110000000000101011.half true true

private theorem check_1100000000001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001010111) (main:=2) ![(965/524288:ℚ), (1091/1048576:ℚ), (1:ℚ)] ![(43/16384:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011 :=
  adaptiveCornerCheck_split box_110000000000101011 true check_1100000000001010110 check_1100000000001010111

private theorem check_11000000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101 :=
  adaptiveCornerCheck_split box_11000000000010101 false check_110000000000101010 check_110000000000101011

private theorem check_1100000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010 :=
  adaptiveCornerCheck_split box_1100000000001010 true check_11000000000010100 check_11000000000010101

private def box_1100000000001011 : RayRectangle := box_110000000000101.half false true

private def box_11000000000010110 : RayRectangle := box_1100000000001011.half true false

private def box_110000000000101100 : RayRectangle := box_11000000000010110.half false false

private def box_1100000000001011000 : RayRectangle := box_110000000000101100.half true false

private def box_11000000000010110000 : RayRectangle := box_1100000000001011000.half false false

private def box_110000000000101100000 : RayRectangle := box_11000000000010110000.half true false

private def pw1031 := cornerPower qLo qHi (9/1024:ℚ) (5510944619,5510944623) (by decide +kernel)

private def pw1032 := cornerPower qLo qHi (33519349/33554432:ℚ) (9983433415715,9983433415718) (by decide +kernel)

private def pw1033 := cornerPower qLo qHi (329995/33554432:ℚ) (6585607705,6585607708) (by decide +kernel)

private def pw1034 := cornerPower qLo qHi (821515/33554432:ℚ) (27951968735,27951968739) (by decide +kernel)

private def pw1035 := cornerPower qLo qHi (32438005/33554432:ℚ) (9477805218051,9477805218058) (by decide +kernel)

private def pt237 : CornerPoint qLo qHi := ⟨pw650,pw1031,![pw1032,pw1033,pw1034,pw1035]⟩

private def pw1036 := cornerPower qLo qHi (33546471/33554432:ℚ) (9996239837750,9996239837753) (by decide +kernel)

private def pw1037 := cornerPower qLo qHi (302873/33554432:ℚ) (5748586559,5748586562) (by decide +kernel)

private def pw1038 := cornerPower qLo qHi (859929/33554432:ℚ) (30051718173,30051718177) (by decide +kernel)

private def pw1039 := cornerPower qLo qHi (32399591/33554432:ℚ) (9460021945227,9460021945233) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw784,pw1031,![pw1036,pw1037,pw1038,pw1039]⟩

private def gap119Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (9/1024:ℚ) pw241.cert.values.hi

private theorem gap119 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((9/1024:ℚ):ℝ) (gap119Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101100000 : Fin 3 → ℚ := ![(9561/32768:ℚ), (755/4096:ℚ), (-16296393/16777216:ℚ)]

private def mixed_110000000000101100000 : ℚ := (-435/32:ℚ)

private def form_110000000000101100000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101100000 mixed_110000000000101100000

private theorem check_110000000000101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101100000) (cross:=mixed_110000000000101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101100000) (ps:=profiles) box_110000000000101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt237 pt193 pt238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap95Cap) (gy:=gap119Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) hp (by decide +kernel) hx hy)

private def box_110000000000101100001 : RayRectangle := box_11000000000010110000.half true true

private def box_1100000000001011000010 : RayRectangle := box_110000000000101100001.half false false

private def pw1040 := cornerPower qLo qHi (25/1024:ℚ) (27827227897,27827227901) (by decide +kernel)

private def pw1041 := cornerPower qLo qHi (33533017/33554432:ℚ) (9989886392483,9989886392486) (by decide +kernel)

private def pw1042 := cornerPower qLo qHi (316327/33554432:ℚ) (6158548372,6158548376) (by decide +kernel)

private def pw1043 := cornerPower qLo qHi (840615/33554432:ℚ) (28988979247,28988979251) (by decide +kernel)

private def pw1044 := cornerPower qLo qHi (32418905/33554432:ℚ) (9468961575191,9468961575197) (by decide +kernel)

private def pt239 : CornerPoint qLo qHi := ⟨pw1040,pw1031,![pw1041,pw1042,pw1043,pw1044]⟩

private def pw1045 := cornerPower qLo qHi (33551597/33554432:ℚ) (9998660904868,9998660904871) (by decide +kernel)

private def pw1046 := cornerPower qLo qHi (330515/33554432:ℚ) (6602063198,6602063201) (by decide +kernel)

private def pw1047 := cornerPower qLo qHi (822035/33554432:ℚ) (27980016588,27980016593) (by decide +kernel)

private def pw1048 := cornerPower qLo qHi (32404717/33554432:ℚ) (9462394249030,9462394249036) (by decide +kernel)

private def pt240 : CornerPoint qLo qHi := ⟨pw1040,pw689,![pw1045,pw1046,pw1047,pw1048]⟩

private def gap120Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (25/1024:ℚ) pw668.cert.values.hi

private theorem gap120 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((25/1024:ℚ):ℝ) (gap120Cap:ℝ) :=
  momentBlendGap_rational_separated pw668 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1049 := cornerPower (2-qHi) (2-qLo) (1024/9:ℚ) (71341287245400,71341287249004) (by decide +kernel)

private def gap121Cap : ℚ := cornerBlendUpper qHi (9/1024:ℚ) (5/512:ℚ) pw1049.cert.values.hi

private theorem gap121 : MomentBlendGap criticalQ ((9/1024:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap121Cap:ℝ) :=
  momentBlendGap_rational_separated pw1049 (B:=(9/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001011000010 : Fin 3 → ℚ := ![(4633/16384:ℚ), (3129/16384:ℚ), (-8147403/8388608:ℚ)]

private def mixed_1100000000001011000010 : ℚ := (-213/16:ℚ)

private def form_1100000000001011000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001011000010 mixed_1100000000001011000010

private theorem check_1100000000001011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001011000010) (cross:=mixed_1100000000001011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001011000010) (ps:=profiles) box_1100000000001011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt237 pt203 pt239 pt240 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap120Cap) (gy:=gap121Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) hp (by decide +kernel) hx hy)

private def box_1100000000001011000011 : RayRectangle := box_110000000000101100001.half false true

private theorem check_1100000000001011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011000011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001011000011) (main:=2) ![(2759/1048576:ℚ), (269/524288:ℚ), (1:ℚ)] ![(781/262144:ℚ), (689/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101100001 :=
  adaptiveCornerCheck_split box_110000000000101100001 false check_1100000000001011000010 check_1100000000001011000011

private theorem check_11000000000010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110000 :=
  adaptiveCornerCheck_split box_11000000000010110000 true check_110000000000101100000 check_110000000000101100001

private def box_11000000000010110001 : RayRectangle := box_1100000000001011000.half false true

private theorem check_11000000000010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010110001) (main:=2) ![(1469/524288:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (689/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011000 :=
  adaptiveCornerCheck_split box_1100000000001011000 false check_11000000000010110000 check_11000000000010110001

private def box_1100000000001011001 : RayRectangle := box_110000000000101100.half true true

private theorem check_1100000000001011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001011001) (main:=2) ![(323/131072:ℚ), (159/262144:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101100 :=
  adaptiveCornerCheck_split box_110000000000101100 true check_1100000000001011000 check_1100000000001011001

private def box_110000000000101101 : RayRectangle := box_11000000000010110.half false true

private theorem check_110000000000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000101101) (main:=2) ![(827/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110 :=
  adaptiveCornerCheck_split box_11000000000010110 false check_110000000000101100 check_110000000000101101

private def box_11000000000010111 : RayRectangle := box_1100000000001011.half true true

private theorem check_11000000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000010111) (main:=2) ![(323/131072:ℚ), (213/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011 :=
  adaptiveCornerCheck_split box_1100000000001011 true check_11000000000010110 check_11000000000010111

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_split box_110000000000101 false check_1100000000001010 check_1100000000001011

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def box_110000000000110 : RayRectangle := box_11000000000011.half false false

private def box_1100000000001100 : RayRectangle := box_110000000000110.half true false

private def box_11000000000011000 : RayRectangle := box_1100000000001100.half false false

private def box_110000000000110000 : RayRectangle := box_11000000000011000.half true false

private def box_1100000000001100000 : RayRectangle := box_110000000000110000.half false false

private def box_11000000000011000000 : RayRectangle := box_1100000000001100000.half true false

private def box_110000000000110000000 : RayRectangle := box_11000000000011000000.half false false

private def box_1100000000001100000000 : RayRectangle := box_110000000000110000000.half true false

private def pw1050 := cornerPower qLo qHi (17/1024:ℚ) (15100900715,15100900719) (by decide +kernel)

private def pw1051 := cornerPower qLo qHi (33530699/33554432:ℚ) (9988791903076,9988791903079) (by decide +kernel)

private def pw1052 := cornerPower qLo qHi (580789/33554432:ℚ) (16133241002,16133241006) (by decide +kernel)

private def pw1053 := cornerPower qLo qHi (548021/33554432:ℚ) (14714550321,14714550325) (by decide +kernel)

private def pw1054 := cornerPower qLo qHi (32449355/33554432:ℚ) (9483061914952,9483061914958) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw203,pw1050,![pw1051,pw1052,pw1053,pw1054]⟩

private def pw1055 := cornerPower qLo qHi (33532065/33554432:ℚ) (9989436881555,9989436881558) (by decide +kernel)

private def pw1056 := cornerPower qLo qHi (546655/33554432:ℚ) (14656460152,14656460156) (by decide +kernel)

private def pw1057 := cornerPower qLo qHi (579423/33554432:ℚ) (16073141071,16073141074) (by decide +kernel)

private def pw1058 := cornerPower qLo qHi (32450721/33554432:ℚ) (9483694643683,9483694643689) (by decide +kernel)

private def pt242 : CornerPoint qLo qHi := ⟨pw1050,pw203,![pw1055,pw1056,pw1057,pw1058]⟩

private def pw1059 := cornerPower qLo qHi (4193449/4194304:ℚ) (9996769280099,9996769280102) (by decide +kernel)

private def pw1060 := cornerPower qLo qHi (70487/4194304:ℚ) (15395840502,15395840505) (by decide +kernel)

private def pw1061 := cornerPower qLo qHi (4054185/4194304:ℚ) (9475709786409,9475709786416) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw1050,pw1050,![pw1059,pw1060,pw1060,pw1061]⟩

private def gap122Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (17/1024:ℚ) pw216.cert.values.hi

private theorem gap122 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap122Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001100000000 : Fin 3 → ℚ := ![(2789/16384:ℚ), (4155/16384:ℚ), (-8137651/8388608:ℚ)]

private def mixed_1100000000001100000000 : ℚ := (-97/8:ℚ)

private def form_1100000000001100000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001100000000 mixed_1100000000001100000000

private theorem check_1100000000001100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001100000000) (cross:=mixed_1100000000001100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001100000000) (ps:=profiles) box_1100000000001100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt241 pt242 pt243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap122Cap) (gy:=gap122Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) hp (by decide +kernel) hx hy)

private def box_1100000000001100000001 : RayRectangle := box_110000000000110000000.half true true

private def box_11000000000011000000010 : RayRectangle := box_1100000000001100000001.half false false

private def box_110000000000110000000100 : RayRectangle := box_11000000000011000000010.half true false

private def pw1062 := cornerPower qLo qHi (35/2048:ℚ) (15810883800,15810883804) (by decide +kernel)

private def pw1063 := cornerPower qLo qHi (33538293/33554432:ℚ) (9992377724923,9992377724927) (by decide +kernel)

private def pw1064 := cornerPower qLo qHi (589579/33554432:ℚ) (16521950647,16521950651) (by decide +kernel)

private def pw1065 := cornerPower qLo qHi (540427/33554432:ℚ) (14392686456,14392686460) (by decide +kernel)

private def pw1066 := cornerPower qLo qHi (32440565/33554432:ℚ) (9478990775556,9478990775562) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw203,pw1062,![pw1063,pw1064,pw1065,pw1066]⟩

private def pw1067 := cornerPower qLo qHi (33/2048:ℚ) (14403029479,14403029483) (by decide +kernel)

private def pw1068 := cornerPower qLo qHi (16769585/16777216:ℚ) (9992791867417,9992791867420) (by decide +kernel)

private def pw1069 := cornerPower qLo qHi (286159/16777216:ℚ) (15761879822,15761879826) (by decide +kernel)

private def pw1070 := cornerPower qLo qHi (277967/16777216:ℚ) (15052721486,15052721489) (by decide +kernel)

private def pw1071 := cornerPower qLo qHi (16220721/16777216:ℚ) (9479396934209,9479396934215) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw1067,pw1050,![pw1068,pw1069,pw1070,pw1071]⟩

private def pw1072 := cornerPower qLo qHi (8386703/8388608:ℚ) (9996400889145,9996400889148) (by decide +kernel)

private def pw1073 := cornerPower qLo qHi (145265/8388608:ℚ) (16145174033,16145174037) (by decide +kernel)

private def pw1074 := cornerPower qLo qHi (137073/8388608:ℚ) (14726084877,14726084881) (by decide +kernel)

private def pw1075 := cornerPower qLo qHi (8108175/8388608:ℚ) (9475348602212,9475348602218) (by decide +kernel)

private def pt246 : CornerPoint qLo qHi := ⟨pw1067,pw1062,![pw1072,pw1073,pw1074,pw1075]⟩

private def gap123Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (33/2048:ℚ) pw216.cert.values.hi

private theorem gap123 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((33/2048:ℚ):ℝ) (gap123Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1076 := cornerPower (2-qHi) (2-qLo) (1024/17:ℚ) (54790456989898,54790456992295) (by decide +kernel)

private def gap124Cap : ℚ := cornerBlendUpper qHi (17/1024:ℚ) (35/2048:ℚ) pw1076.cert.values.hi

private theorem gap124 : MomentBlendGap criticalQ ((17/1024:ℚ):ℝ) ((35/2048:ℚ):ℝ) (gap124Cap:ℝ) :=
  momentBlendGap_rational_separated pw1076 (B:=(17/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110000000100 : Fin 3 → ℚ := ![(1353/8192:ℚ), (1067/4096:ℚ), (-16276439/16777216:ℚ)]

private def mixed_110000000000110000000100 : ℚ := (-12:ℚ)

private def form_110000000000110000000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110000000100 mixed_110000000000110000000100

private theorem check_110000000000110000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110000000100) (cross:=mixed_110000000000110000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110000000100) (ps:=profiles) box_110000000000110000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt241 pt244 pt245 pt246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap123Cap) (gy:=gap124Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) hp (by decide +kernel) hx hy)

private def box_110000000000110000000101 : RayRectangle := box_11000000000011000000010.half true true

private theorem check_110000000000110000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000110000000101) (main:=2) ![(1351/1048576:ℚ), (1559/1048576:ℚ), (1:ℚ)] ![(1521/1048576:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000000010 :=
  adaptiveCornerCheck_split box_11000000000011000000010 true check_110000000000110000000100 check_110000000000110000000101

private def box_11000000000011000000011 : RayRectangle := box_1100000000001100000001.half false true

private theorem check_11000000000011000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000000011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011000000011) (main:=2) ![(1419/1048576:ℚ), (93/65536:ℚ), (1:ℚ)] ![(1595/1048576:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100000001 :=
  adaptiveCornerCheck_split box_1100000000001100000001 false check_11000000000011000000010 check_11000000000011000000011

private theorem check_110000000000110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000000 :=
  adaptiveCornerCheck_split box_110000000000110000000 true check_1100000000001100000000 check_1100000000001100000001

private def box_110000000000110000001 : RayRectangle := box_11000000000011000000.half false true

private def box_1100000000001100000010 : RayRectangle := box_110000000000110000001.half true false

private def box_11000000000011000000100 : RayRectangle := box_1100000000001100000010.half false false

private def box_110000000000110000001000 : RayRectangle := box_11000000000011000000100.half true false

private def pw1077 := cornerPower qLo qHi (33539853/33554432:ℚ) (9993114402391,9993114402394) (by decide +kernel)

private def pw1078 := cornerPower qLo qHi (555251/33554432:ℚ) (15023420962,15023420966) (by decide +kernel)

private def pw1079 := cornerPower qLo qHi (571635/33554432:ℚ) (15732076913,15732076916) (by decide +kernel)

private def pw1080 := cornerPower qLo qHi (32442125/33554432:ℚ) (9479713251497,9479713251503) (by decide +kernel)

private def pt247 : CornerPoint qLo qHi := ⟨pw1050,pw1067,![pw1077,pw1078,pw1079,pw1080]⟩

private def pw1081 := cornerPower qLo qHi (16770171/16777216:ℚ) (9993345326569,9993345326572) (by decide +kernel)

private def pw1082 := cornerPower qLo qHi (269189/16777216:ℚ) (14306292442,14306292445) (by decide +kernel)

private def pw1083 := cornerPower qLo qHi (293765/16777216:ℚ) (16431035054,16431035058) (by decide +kernel)

private def pw1084 := cornerPower qLo qHi (16221307/16777216:ℚ) (9479939724100,9479939724107) (by decide +kernel)

private def pt248 : CornerPoint qLo qHi := ⟨pw1062,pw203,![pw1081,pw1082,pw1083,pw1084]⟩

private def pw1085 := cornerPower qLo qHi (33548179/33554432:ℚ) (9997046521210,9997046521213) (by decide +kernel)

private def pw1086 := cornerPower qLo qHi (546925/33554432:ℚ) (14667935378,14667935382) (by decide +kernel)

private def pw1087 := cornerPower qLo qHi (579693/33554432:ℚ) (16085013702,16085013705) (by decide +kernel)

private def pw1088 := cornerPower qLo qHi (32434067/33554432:ℚ) (9475981604021,9475981604028) (by decide +kernel)

private def pt249 : CornerPoint qLo qHi := ⟨pw1062,pw1067,![pw1085,pw1086,pw1087,pw1088]⟩

private def shift_110000000000110000001000 : Fin 3 → ℚ := ![(1483/8192:ℚ), (1035/4096:ℚ), (-16277527/16777216:ℚ)]

private def mixed_110000000000110000001000 : ℚ := (-49/4:ℚ)

private def form_110000000000110000001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110000001000 mixed_110000000000110000001000

private theorem check_110000000000110000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110000001000) (cross:=mixed_110000000000110000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110000001000) (ps:=profiles) box_110000000000110000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt242 pt247 pt248 pt249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw189,pw125] (by decide +kernel) (gx:=gap124Cap) (gy:=gap123Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) hp (by decide +kernel) hx hy)

private def box_110000000000110000001001 : RayRectangle := box_11000000000011000000100.half true true

private theorem check_110000000000110000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000110000001001) (main:=2) ![(93/65536:ℚ), (1419/1048576:ℚ), (1:ℚ)] ![(1669/1048576:ℚ), (1595/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000000100 :=
  adaptiveCornerCheck_split box_11000000000011000000100 true check_110000000000110000001000 check_110000000000110000001001

private def box_11000000000011000000101 : RayRectangle := box_1100000000001100000010.half false true

private theorem check_11000000000011000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011000000101) (main:=2) ![(1559/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(873/524288:ℚ), (1595/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100000010 :=
  adaptiveCornerCheck_split box_1100000000001100000010 false check_11000000000011000000100 check_11000000000011000000101

private def box_1100000000001100000011 : RayRectangle := box_110000000000110000001.half true true

private theorem check_1100000000001100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100000011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001100000011) (main:=2) ![(93/65536:ℚ), (93/65536:ℚ), (1:ℚ)] ![(873/524288:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000001 :=
  adaptiveCornerCheck_split box_110000000000110000001 true check_1100000000001100000010 check_1100000000001100000011

private theorem check_11000000000011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000000 :=
  adaptiveCornerCheck_split box_11000000000011000000 false check_110000000000110000000 check_110000000000110000001

private def box_11000000000011000001 : RayRectangle := box_1100000000001100000.half true true

private theorem check_11000000000011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011000001) (main:=2) ![(1351/1048576:ℚ), (1631/1048576:ℚ), (1:ℚ)] ![(873/524288:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100000 :=
  adaptiveCornerCheck_split box_1100000000001100000 true check_11000000000011000000 check_11000000000011000001

private def box_1100000000001100001 : RayRectangle := box_110000000000110000.half false true

private theorem check_1100000000001100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001100001) (main:=2) ![(1631/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000 :=
  adaptiveCornerCheck_split box_110000000000110000 false check_1100000000001100000 check_1100000000001100001

private def box_110000000000110001 : RayRectangle := box_11000000000011000.half true true

private theorem check_110000000000110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000110001) (main:=2) ![(1351/1048576:ℚ), (965/524288:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000 :=
  adaptiveCornerCheck_split box_11000000000011000 true check_110000000000110000 check_110000000000110001

private def box_11000000000011001 : RayRectangle := box_1100000000001100.half false true

private theorem check_11000000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011001) (main:=2) ![(965/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(43/16384:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100 :=
  adaptiveCornerCheck_split box_1100000000001100 false check_11000000000011000 check_11000000000011001

private def box_1100000000001101 : RayRectangle := box_110000000000110.half true true

private theorem check_1100000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001101) (main:=2) ![(1351/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(43/16384:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110 :=
  adaptiveCornerCheck_split box_110000000000110 true check_1100000000001100 check_1100000000001101

private def box_110000000000111 : RayRectangle := box_11000000000011.half false true

private theorem check_110000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111) (main:=2) ![(323/131072:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_split box_11000000000011 false check_110000000000110 check_110000000000111

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half false false

private def box_110000000001000 : RayRectangle := box_11000000000100.half true false

private def box_1100000000010000 : RayRectangle := box_110000000001000.half false false

private def box_11000000000100000 : RayRectangle := box_1100000000010000.half true false

private def box_110000000001000000 : RayRectangle := box_11000000000100000.half false false

private def pw1089 := cornerPower qLo qHi (33461031/33554432:ℚ) (9955917443929,9955917443932) (by decide +kernel)

private def pw1090 := cornerPower qLo qHi (1404121/33554432:ℚ) (65369369518,65369369523) (by decide +kernel)

private def pw1091 := cornerPower qLo qHi (93401/33554432:ℚ) (890818885,890818888) (by decide +kernel)

private def pw1092 := cornerPower qLo qHi (32150311/33554432:ℚ) (9344920814123,9344920814130) (by decide +kernel)

private def pt250 : CornerPoint qLo qHi := ⟨pw3,pw380,![pw1089,pw1090,pw1091,pw1092]⟩

private def pw1093 := cornerPower qLo qHi (16720127/16777216:ℚ) (9946121079939,9946121079942) (by decide +kernel)

private def pw1094 := cornerPower qLo qHi (581377/16777216:ℚ) (48477410192,48477410197) (by decide +kernel)

private def pw1095 := cornerPower qLo qHi (89857/16777216:ℚ) (2513529097,2513529100) (by decide +kernel)

private def pw1096 := cornerPower qLo qHi (16163071/16777216:ℚ) (9426053994162,9426053994169) (by decide +kernel)

private def pt251 : CornerPoint qLo qHi := ⟨pw378,pw89,![pw1093,pw1094,pw1095,pw1096]⟩

private def pw1097 := cornerPower qLo qHi (33510431/33554432:ℚ) (9979223852727,9979223852730) (by decide +kernel)

private def pw1098 := cornerPower qLo qHi (1354721/33554432:ℚ) (61761910957,61761910962) (by decide +kernel)

private def pw1099 := cornerPower qLo qHi (109537/33554432:ℚ) (1146789180,1146789183) (by decide +kernel)

private def pw1100 := cornerPower qLo qHi (32134175/33554432:ℚ) (9337488200397,9337488200404) (by decide +kernel)

private def pt252 : CornerPoint qLo qHi := ⟨pw378,pw380,![pw1097,pw1098,pw1099,pw1100]⟩

private def shift_110000000001000000 : Fin 3 → ℚ := ![(579/16384:ℚ), (64453/131072:ℚ), (-31935/32768:ℚ)]

private def mixed_110000000001000000 : ℚ := (-1779/128:ℚ)

private def form_110000000001000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000001000000 mixed_110000000001000000

private theorem check_110000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001000000) (cross:=mixed_110000000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001000000) (ps:=profiles) box_110000000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt250 pt251 pt252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw90,pw189,pw125] (by decide +kernel) (gx:=gap97Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_110000000001000001 : RayRectangle := box_11000000000100000.half false true

private theorem check_110000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000001000001) (main:=2) ![(3/65536:ℚ), (1/256:ℚ), (1:ℚ)] ![(81/524288:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100000 :=
  adaptiveCornerCheck_split box_11000000000100000 false check_110000000001000000 check_110000000001000001

private def box_11000000000100001 : RayRectangle := box_1100000000010000.half true true

private theorem check_11000000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000100001) (main:=2) ![(0:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(81/524288:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010000 :=
  adaptiveCornerCheck_split box_1100000000010000 true check_11000000000100000 check_11000000000100001

private def box_1100000000010001 : RayRectangle := box_110000000001000.half false true

private theorem check_1100000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000010001) (main:=2) ![(147/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(121/262144:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000 :=
  adaptiveCornerCheck_split box_110000000001000 false check_1100000000010000 check_1100000000010001

private def box_110000000001001 : RayRectangle := box_11000000000100.half true true

private theorem check_110000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000001001) (main:=2) ![(0:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_split box_11000000000100 true check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000101) (main:=2) ![(445/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000011) (main:=2) ![(1351/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def box_1100000000100000 : RayRectangle := box_110000000010000.half true false

private def box_11000000001000000 : RayRectangle := box_1100000000100000.half false false

private def box_110000000010000000 : RayRectangle := box_11000000001000000.half true false

private def box_1100000000100000000 : RayRectangle := box_110000000010000000.half false false

private def pw1101 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw1102 := cornerPower qLo qHi (33466493/33554432:ℚ) (9958493369969,9958493369972) (by decide +kernel)

private def pw1103 := cornerPower qLo qHi (87939/33554432:ℚ) (809675394,809675397) (by decide +kernel)

private def pw1104 := cornerPower qLo qHi (1267587/33554432:ℚ) (55585248371,55585248376) (by decide +kernel)

private def pw1105 := cornerPower qLo qHi (32286845/33554432:ℚ) (9407898838900,9407898838907) (by decide +kernel)

private def pt253 : CornerPoint qLo qHi := ⟨pw1101,pw3,![pw1102,pw1103,pw1104,pw1105]⟩

private def pw1106 := cornerPower qLo qHi (16756745/16777216:ℚ) (9980667718477,9980667718481) (by decide +kernel)

private def pw1107 := cornerPower qLo qHi (53239/16777216:ℚ) (1096445453,1096445456) (by decide +kernel)

private def pw1108 := cornerPower qLo qHi (610295/16777216:ℚ) (52354441978,52354441983) (by decide +kernel)

private def pw1109 := cornerPower qLo qHi (16134153/16777216:ℚ) (9399338334044,9399338334051) (by decide +kernel)

private def pt254 : CornerPoint qLo qHi := ⟨pw1101,pw378,![pw1106,pw1107,pw1108,pw1109]⟩

private def gap125Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw189.cert.values.hi

private theorem gap125 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap125Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100000000 : Fin 3 → ℚ := ![(14471/32768:ℚ), (1629/8192:ℚ), (-16359931/16777216:ℚ)]

private def mixed_1100000000100000000 : ℚ := (-2305/128:ℚ)

private def form_1100000000100000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100000000 mixed_1100000000100000000

private theorem check_1100000000100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100000000) (cross:=mixed_1100000000100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100000000) (ps:=profiles) box_1100000000100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt186 pt253 pt254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw189,pw90,pw125] (by decide +kernel) (gx:=gap125Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap125) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_1100000000100000001 : RayRectangle := box_110000000010000000.half false true

private theorem check_1100000000100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100000001) (main:=2) ![(4945/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (27/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000000 :=
  adaptiveCornerCheck_split box_110000000010000000 false check_1100000000100000000 check_1100000000100000001

private def box_110000000010000001 : RayRectangle := box_11000000001000000.half true true

private theorem check_110000000010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010000001) (main:=2) ![⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(966065892,966065895),
    (260122948735,260122948755),
    (390184423104,390184423130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9403112377661,9403112377668),
    (9746361034200,9746361034208),
    (9804414512231,9804414512238)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000000 :=
  adaptiveCornerCheck_split box_11000000001000000 true check_110000000010000000 check_110000000010000001

private def box_11000000001000001 : RayRectangle := box_1100000000100000.half false true

private theorem check_11000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001000001) (main:=2) ![(5853/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000 :=
  adaptiveCornerCheck_split box_1100000000100000 false check_11000000001000000 check_11000000001000001

private def box_1100000000100001 : RayRectangle := box_110000000010000.half true true

private theorem check_1100000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100001) (main:=2) ![(1/256:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_split box_110000000010000 true check_1100000000100000 check_1100000000100001

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010001) (main:=2) ![(1959/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001) (main:=2) ![(1/256:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000101) (main:=2) ![(1/256:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000011) (main:=2) ![(1/256:ℚ), (1/256:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000001) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000001) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000001) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100001) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110001) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11001) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1101) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def pw1110 := cornerPower qLo qHi (38862595/33554432:ℚ) (12620946558672,12620946558695) (by decide +kernel)

private def pw1111 := cornerPower qLo qHi (5308163/33554432:ℚ) (537963844333,537963844347) (by decide +kernel)

private def pw1112 := cornerPower qLo qHi (11469053/33554432:ℚ) (1824127064075,1824127064098) (by decide +kernel)

private def pw1113 := cornerPower qLo qHi (22085379/33554432:ℚ) (5153466186349,5153466186375) (by decide +kernel)

private def pt255 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw1110,pw1111,pw1112,pw1113]⟩

private def pw1114 := cornerPower qLo qHi (53845399/33554432:ℚ) (21161636479313,21161636479423) (by decide +kernel)

private def pw1115 := cornerPower qLo qHi (13263465/33554432:ℚ) (2296745508199,2296745508225) (by decide +kernel)

private def pw1116 := cornerPower qLo qHi (3513751/33554432:ℚ) (279750052771,279750052780) (by decide +kernel)

private def pt256 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw1114,pw1115,pw1116,pw1116]⟩

private def pw1117 := cornerPower qLo qHi (46018333/33554432:ℚ) (16497826282090,16497826282149) (by decide +kernel)

private def pw1118 := cornerPower qLo qHi (12463901/33554432:ℚ) (2081201477146,2081201477171) (by decide +kernel)

private def pw1119 := cornerPower qLo qHi (21090531/33554432:ℚ) (4790410096371,4790410096398) (by decide +kernel)

private def pt257 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw1117,pw1118,pw1119,pw1118]⟩

private def pw1120 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw1121 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt258 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1120,pw1121,pw1121,pw1121]⟩

private def gap126Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap126 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap126Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw1122 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(616435/4194304:ℚ), (6570739/16777216:ℚ), (-14929641/16777216:ℚ)]

private def mixed_111 : ℚ := (-4776327/8388608:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt255 pt256 pt257 pt258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw1122,pw19,pw17,pw31] (by decide +kernel) (gx:=gap11Cap) (gy:=gap126Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap126) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)], ![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaLowerHigh4RationalMonotoneChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)], ![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh4RationalMonotoneChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

