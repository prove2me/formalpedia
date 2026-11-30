-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:26:24.486362+00:00
-- url     : https://prove2.me/submissions/d7052aa7-e7f7-406b-80ed-cebd58f0224a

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111111Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)],![(54877007/500000000:ℚ), (436074371/1000000000:ℚ), (90834323/200000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)],![(109956807/1000000000:ℚ), (84169423/200000000:ℚ), (234598039/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)],![(9198907/100000000:ℚ), (219514951/500000000:ℚ), (117245257/250000000:ℚ)]⟩,
  ⟨![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)],![(46012109/500000000:ℚ), (5312201/12500000:ℚ), (241499851/500000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def box_00000 : RayRectangle := box_0000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (13227691/16777216:ℚ) (6860804457751,6860804457771) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (20326741/16777216:ℚ) (13555115696325,13555115696356) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (22445229/33554432:ℚ) (5287185826828,5287185826854) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (36275027/33554432:ℚ) (11315231065023,11315231065035) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (30833837/33554432:ℚ) (8745738765150,8745738765161) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1120499/2097152:ℚ) (3702917084564,3702917084592) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2025229/2097152:ℚ) (9461906904561,9461906904568) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2169075/2097152:ℚ) (10548998651004,10548998651011) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (15687929/33554432:ℚ) (2996886555992,2996886556019) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26255111/33554432:ℚ) (6778668296370,6778668296390) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (24076537/33554432:ℚ) (5909059338580,5909059338604) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (32465145/33554432:ℚ) (9490376765213,9490376765219) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00000 : Fin 3 → ℚ := ![(12148987/8388608:ℚ), (3470801/4194304:ℚ), (3724347/4194304:ℚ)]

private def mixed_00000 : ℚ := (885049/1048576:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 0 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half true true

private def box_000010 : RayRectangle := box_00001.half false false

private def pw23 := cornerPower qLo qHi (16715423/33554432:ℚ) (3313895458311,3313895458339) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33616225/33554432:ℚ) (10029203989265,10029203989268) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (33492639/33554432:ℚ) (9970827453869,9970827453872) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (74449/131072:ℚ) (4079925993583,4079925993611) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (122159/131072:ℚ) (8943855663843,8943855663853) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (107217/131072:ℚ) (7273072649615,7273072649634) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw28]⟩

private def pw29 := cornerPower qLo qHi (15154501/33554432:ℚ) (2836990407743,2836990407770) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (26788539/33554432:ℚ) (6998247530964,6998247530984) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (31931717/33554432:ℚ) (9244417043651,9244417043659) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (23543109/33554432:ℚ) (5702907619186,5702907619211) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw29,pw30,pw31,pw32]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_000010 : Fin 3 → ℚ := ![(30392243/16777216:ℚ), (1571027/1048576:ℚ), (2882975/2097152:ℚ)]

private def mixed_000010 : ℚ := (1825363/1048576:ℚ)

private def form_000010 : CornerBilinear := cornerBilinearOf 0 shift_000010 mixed_000010

private theorem check_000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000010) (cross:=mixed_000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000010) (ps:=profiles) box_000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000011 : RayRectangle := box_00001.half false true

private def pw37 := cornerPower qLo qHi (5906227/16777216:ℚ) (1911448189780,1911448189804) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (10870989/16777216:ℚ) (5027041678750,5027041678776) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (14294835/16777216:ℚ) (7758549233496,7758549233513) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw37,pw38,pw39,pw39]⟩

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_000011 : Fin 3 → ℚ := ![(7135249/8388608:ℚ), (910193/4194304:ℚ), (376765/4194304:ℚ)]

private def mixed_000011 : ℚ := (3621/131072:ℚ)

private def form_000011 : CornerBilinear := cornerBilinearOf 0 shift_000011 mixed_000011

private theorem check_000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000011) (cross:=mixed_000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000011) (ps:=profiles) box_000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw21,pw41,pw41] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_split box_00001 false check_000010 check_000011

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 true check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half false true

private def pw42 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (11473137/33554432:ℚ) (1825156685281,1825156685305) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (22081295/33554432:ℚ) (5151955842577,5151955842603) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (45027569/33554432:ℚ) (15938412231160,15938412231213) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw42,pw0,![pw43,pw44,pw43,pw45]⟩

private def pw46 := cornerPower qLo qHi (16891/131072:ℚ) (388699412650,388699412661) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (48645/131072:ℚ) (2078348959937,2078348959962) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (82427/131072:ℚ) (4794291851533,4794291851560) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (147963/131072:ℚ) (12118182842046,12118182842065) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw46,pw47,pw48,pw49]⟩

private def gap3Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(13952271/16777216:ℚ), (-133261/8388608:ℚ), (1239567/8388608:ℚ)]

private def mixed_0001 : ℚ := (-1033511/4194304:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw41,pw51,pw52] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def pw53 := cornerPower qLo qHi (6511195/16777216:ℚ) (2230933330655,2230933330680) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (14460325/16777216:ℚ) (7901391861890,7901391861905) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (19094107/16777216:ℚ) (12275588766286,12275588766305) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw53,pw54,pw55,pw53]⟩

private def pw56 := cornerPower qLo qHi (9958397/33554432:ℚ) (1458265027998,1458265028020) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (23596035/33554432:ℚ) (5723240829759,5723240829783) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (35124221/33554432:ℚ) (10751580188502,10751580188511) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (18347005/33554432:ℚ) (3841024371268,3841024371296) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw60.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_001000 : Fin 3 → ℚ := ![(7838317/16777216:ℚ), (-46595/524288:ℚ), (-5511013/4194304:ℚ)]

private def mixed_001000 : ℚ := (-1503071/1048576:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 0 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw61,pw62,pw63] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half false true

private def pw64 := cornerPower qLo qHi (8079579/33554432:ℚ) (1046937484861,1046937484880) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (17086245/33554432:ℚ) (3431170668158,3431170668185) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (33245403/33554432:ℚ) (9854422115347,9854422115351) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (24856795/33554432:ℚ) (6215439452543,6215439452566) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_001001 : Fin 3 → ℚ := ![(10146371/8388608:ℚ), (3778715/4194304:ℚ), (3387887/4194304:ℚ)]

private def mixed_001001 : ℚ := (1463229/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt7 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw19,pw22,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw69 := cornerPower qLo qHi (11227353/33554432:ℚ) (1763574843052,1763574843075) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (26521383/33554432:ℚ) (6887953041863,6887953041883) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (40587481/33554432:ℚ) (13520252382166,13520252382196) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw69,pw70,pw71,pw69]⟩

private def pw72 := cornerPower qLo qHi (5252313/33554432:ℚ) (529020282554,529020282567) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15719207/33554432:ℚ) (3006362353363,3006362353390) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (34612441/33554432:ℚ) (10504345514158,10504345514165) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (22029529/33554432:ℚ) (5132825920186,5132825920212) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw77.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(6097497/8388608:ℚ), (1381339/8388608:ℚ), (-1762343/2097152:ℚ)]

private def mixed_001010 : ℚ := (-1032229/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw51,pw20,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw79 := cornerPower qLo qHi (9471661/33554432:ℚ) (1346922048582,1346922048604) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (24082771/33554432:ℚ) (5911484513154,5911484513178) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (43026093/33554432:ℚ) (14830215178648,14830215178690) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw42,![pw79,pw80,pw81,pw79]⟩

private def pw82 := cornerPower qLo qHi (3633513/33554432:ℚ) (295012537482,295012537491) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (13143703/33554432:ℚ) (2263962862245,2263962862270) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (37187945/33554432:ℚ) (11769884543232,11769884543248) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (20410729/33554432:ℚ) (4547998012221,4547998012249) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw82,pw83,pw84,pw85]⟩

private def gap6Cap : ℚ := 4*(pw76.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(14572581/16777216:ℚ), (637615/2097152:ℚ), (153811/524288:ℚ)]

private def mixed_001011 : ℚ := (34223/262144:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw19,pw87,pw33] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw88 := cornerPower qLo qHi (1062989/4194304:ℚ) (1135414684567,1135414684587) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2082739/4194304:ℚ) (3297096727067,3297096727095) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3160141/4194304:ℚ) (6384448701236,6384448701258) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4208717/4194304:ℚ) (10054519208201,10054519208204) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (4869687/33554432:ℚ) (469252955080,469252955093) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (11907529/33554432:ℚ) (1935889684587,1935889684612) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (30035511/33554432:ℚ) (8389570750004,8389570750017) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw92,pw93,pw94,pw94]⟩

private def pw95 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(3725359/4194304:ℚ), (541531/2097152:ℚ), (658729/4194304:ℚ)]

private def mixed_001100 : ℚ := (49325/524288:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt12 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw96,pw35,pw61] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw97 := cornerPower qLo qHi (1261397/33554432:ℚ) (55155642448,55155642453) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (7127211/33554432:ℚ) (858201450362,858201450379) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (26427221/33554432:ℚ) (6849232873668,6849232873688) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (34815829/33554432:ℚ) (10602345553159,10602345553166) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw97,pw98,pw99,pw100]⟩

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_001101 : Fin 3 → ℚ := ![(7487957/8388608:ℚ), (289385/1048576:ℚ), (1131605/4194304:ℚ)]

private def mixed_001101 : ℚ := (285763/524288:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt9 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw16,pw102,pw62] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def box_00111000 : RayRectangle := box_0011100.half false false

private def pw103 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3231197/16777216:ℚ) (734829931378,734829931394) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (7254563/16777216:ℚ) (2647899273114,2647899273141) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (15814109/16777216:ℚ) (9105542408981,9105542408990) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (13716957/16777216:ℚ) (7267345732953,7267345732971) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw103,pw15,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (2036841/16777216:ℚ) (353631020169,353631020180) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (6351767/16777216:ℚ) (2144977092688,2144977092713) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (16716905/16777216:ℚ) (9943083454518,9943083454521) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (12522601/16777216:ℚ) (6290274228198,6290274228220) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw103,pw17,![pw108,pw109,pw110,pw111]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw95.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_00111000 : Fin 3 → ℚ := ![(16241955/16777216:ℚ), (1357075/2097152:ℚ), (512051/1048576:ℚ)]

private def mixed_00111000 : ℚ := (219277/131072:ℚ)

private def form_00111000 : CornerBilinear := cornerBilinearOf 0 shift_00111000 mixed_00111000

private theorem check_00111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111000) (cross:=mixed_00111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111000) (ps:=profiles) box_00111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw112,pw22,pw36] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111001 : RayRectangle := box_0011100.half false true

private def pw113 := cornerPower qLo qHi (1580933/16777216:ℚ) (236665674769,236665674778) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (4710523/16777216:ℚ) (1335531760077,1335531760098) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (16260997/16777216:ℚ) (9516729776303,9516729776310) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (14163845/16777216:ℚ) (7646168595976,7646168595992) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw113,pw114,pw115,pw116]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw60.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_00111001 : Fin 3 → ℚ := ![(17769411/16777216:ℚ), (1866227/2097152:ℚ), (1751113/2097152:ℚ)]

private def mixed_00111001 : ℚ := (680891/262144:ℚ)

private def form_00111001 : CornerBilinear := cornerBilinearOf 0 shift_00111001 mixed_00111001

private theorem check_00111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111001) (cross:=mixed_00111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111001) (ps:=profiles) box_00111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw118,pw35,pw102] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_split box_0011100 false check_00111000 check_00111001

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw119 := cornerPower qLo qHi (4431541/33554432:ℚ) (404118473771,404118473783) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (14442827/33554432:ℚ) (2628747676145,2628747676171) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (35888821/33554432:ℚ) (11124887933074,11124887933085) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (21208757/33554432:ℚ) (4833041347640,4833041347666) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw76,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (983509/16777216:ℚ) (111536966403,111536966409) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (4259371/16777216:ℚ) (1138554595275,1138554595294) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (16712149/16777216:ℚ) (9938600236011,9938600236015) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (13566421/16777216:ℚ) (7141343272053,7141343272072) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw76,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw128 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw128.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_00111010 : Fin 3 → ℚ := ![(14710787/16777216:ℚ), (1355705/4194304:ℚ), (-130087/262144:ℚ)]

private def mixed_00111010 : ℚ := (-93519/65536:ℚ)

private def form_00111010 : CornerBilinear := cornerBilinearOf 0 shift_00111010 mixed_00111010

private theorem check_00111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111010) (cross:=mixed_00111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111010) (ps:=profiles) box_00111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw68,pw34,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw130 := cornerPower qLo qHi (1036301/33554432:ℚ) (40391337499,40391337504) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (7352307/33554432:ℚ) (901555784785,901555784802) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (34590733/33554432:ℚ) (10493905624834,10493905624840) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (26202125/33554432:ℚ) (6756998533660,6756998533681) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw130,pw131,pw132,pw133]⟩

private def gap11Cap : ℚ := 4*(pw127.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw135 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111011 : Fin 3 → ℚ := ![(15216305/16777216:ℚ), (399273/1048576:ℚ), (-7415/524288:ℚ)]

private def mixed_00111011 : ℚ := (-132689/262144:ℚ)

private def form_00111011 : CornerBilinear := cornerBilinearOf 0 shift_00111011 mixed_00111011

private theorem check_00111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111011) (cross:=mixed_00111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111011) (ps:=profiles) box_00111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt16 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw118,pw135,pw19] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw136 := cornerPower qLo qHi (3313999/33554432:ℚ) (254966213763,254966213772) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (9268913/33554432:ℚ) (1301511562345,1301511562366) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (28479823/33554432:ℚ) (7711354885700,7711354885716) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (32674127/33554432:ℚ) (9587385345351,9587385345357) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (847717/16777216:ℚ) (88134358188,88134358194) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3346587/16777216:ℚ) (776854308202,776854308218) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (15527781/16777216:ℚ) (8845626953782,8845626953792) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw140,pw141,pw142,pw142]⟩

private def shift_00111100 : Fin 3 → ℚ := ![(15476909/16777216:ℚ), (89997/262144:ℚ), (567843/2097152:ℚ)]

private def mixed_00111100 : ℚ := (11157/32768:ℚ)

private def form_00111100 : CornerBilinear := cornerBilinearOf 0 shift_00111100 mixed_00111100

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100) (cross:=mixed_00111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100) (ps:=profiles) box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw95,pw35,pw35] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw143 := cornerPower qLo qHi (60403/16777216:ℚ) (1339332282,1339332285) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2036749/16777216:ℚ) (353605704214,353605704225) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (14740467/16777216:ℚ) (8145380801033,8145380801047) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (16837619/16777216:ℚ) (10057123453750,10057123453753) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw42,pw17,![pw143,pw144,pw145,pw146]⟩

private def shift_00111101 : Fin 3 → ℚ := ![(15757431/16777216:ℚ), (500249/1048576:ℚ), (956561/2097152:ℚ)]

private def mixed_00111101 : ℚ := (238987/131072:ℚ)

private def form_00111101 : CornerBilinear := cornerBilinearOf 0 shift_00111101 mixed_00111101

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111101) (cross:=mixed_00111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111101) (ps:=profiles) box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt19 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw101,pw21,pw22] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw147 := cornerPower qLo qHi (961913/33554432:ℚ) (35893392036,35893392040) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (5329543/33554432:ℚ) (541402166466,541402166480) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (32419193/33554432:ℚ) (9469094901734,9469094901741) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (30322041/33554432:ℚ) (8516775196475,8516775196487) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw17,pw76,![pw147,pw148,pw149,pw150]⟩

private def shift_001111100 : Fin 3 → ℚ := ![(8230915/8388608:ℚ), (776687/1048576:ℚ), (388191/524288:ℚ)]

private def mixed_001111100 : ℚ := (461327/131072:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw101,pw35,pw21] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def box_0011111010 : RayRectangle := box_001111101.half true false

private def pw151 := cornerPower qLo qHi (683923/16777216:ℚ) (62712989597,62712989603) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4034669/16777216:ℚ) (1044835002728,1044835002747) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (16936851/16777216:ℚ) (10151228127387,10151228127391) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (13266835/16777216:ℚ) (6893011494645,6893011494665) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw127,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (627477/33554432:ℚ) (18236595172,18236595176) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (4615403/33554432:ℚ) (431013615335,431013615347) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (33133333/33554432:ℚ) (9801822893636,9801822893640) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (29987605/33554432:ℚ) (8368371967141,8368371967154) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw17,pw127,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw160 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw160.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111010 : Fin 3 → ℚ := ![(259291/262144:ℚ), (1621519/2097152:ℚ), (113647/131072:ℚ)]

private def mixed_0011111010 : ℚ := (8273/2048:ℚ)

private def form_0011111010 : CornerBilinear := cornerBilinearOf 0 shift_0011111010 mixed_0011111010

private theorem check_0011111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111010) (cross:=mixed_0011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111010) (ps:=profiles) box_0011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw101,pw61,pw102] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0011111011 : RayRectangle := box_001111101.half true true

private def pw161 := cornerPower qLo qHi (9077/4194304:ℚ) (597754118,597754121) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (515211/4194304:ℚ) (360258823902,360258823913) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (4203381/4194304:ℚ) (10034322281338,10034322281341) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (3679093/4194304:ℚ) (8124287801574,8124287801589) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw17,pw42,![pw161,pw162,pw163,pw164]⟩

private def gap13Cap : ℚ := 4*(pw159.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111011 : Fin 3 → ℚ := ![(15886147/16777216:ℚ), (1133467/2097152:ℚ), (-253889/524288:ℚ)]

private def mixed_0011111011 : ℚ := (-55829/16384:ℚ)

private def form_0011111011 : CornerBilinear := cornerBilinearOf 0 shift_0011111011 mixed_0011111011

private theorem check_0011111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111011) (cross:=mixed_0011111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111011) (ps:=profiles) box_0011111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt25 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw60,pw61,pw102] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_split box_001111101 true check_0011111010 check_0011111011

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def box_0011111100 : RayRectangle := box_001111110.half false false

private def pw165 := cornerPower qLo qHi (506443/16777216:ℚ) (38954436709,38954436713) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2639285/16777216:ℚ) (533218064959,533218064972) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (15186507/16777216:ℚ) (8539478516448,8539478516460) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16235083/16777216:ℚ) (9492703221862,9492703221869) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw76,pw17,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (362913/33554432:ℚ) (7656797231,7656797235) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (3831391/33554432:ℚ) (320879353041,320879353051) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (31820193/33554432:ℚ) (9193295906242,9193295906250) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw169,pw170,pw171,pw171]⟩

private def shift_0011111100 : Fin 3 → ℚ := ![(998419/1048576:ℚ), (133281/262144:ℚ), (482151/1048576:ℚ)]

private def mixed_0011111100 : ℚ := (20887/16384:ℚ)

private def form_0011111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111100 mixed_0011111100

private theorem check_0011111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111100) (cross:=mixed_0011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111100) (ps:=profiles) box_0011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw117,pw41,pw41] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0011111101 : RayRectangle := box_001111110.half false true

private def pw172 := cornerPower qLo qHi (80831/16777216:ℚ) (2125283689,2125283693) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1129407/16777216:ℚ) (138877187365,138877187372) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (15647809/16777216:ℚ) (8954244629255,8954244629264) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (16696385/16777216:ℚ) (9923745720479,9923745720482) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw42,pw76,![pw172,pw173,pw174,pw175]⟩

private def shift_0011111101 : Fin 3 → ℚ := ![(8166543/8388608:ℚ), (445753/524288:ℚ), (191527/262144:ℚ)]

private def mixed_0011111101 : ℚ := (367505/65536:ℚ)

private def form_0011111101 : CornerBilinear := cornerBilinearOf 0 shift_0011111101 mixed_0011111101

private theorem check_0011111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111101) (cross:=mixed_0011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111101) (ps:=profiles) box_0011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt28 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw129,pw41,pw61] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_split box_001111110 false check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def box_00111111100 : RayRectangle := box_0011111110.half true false

private def pw176 := cornerPower qLo qHi (13695/4194304:ℚ) (1147170857,1147170860) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (379521/4194304:ℚ) (221927918752,221927918761) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (4076927/4194304:ℚ) (9560095171668,9560095171673) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3945855/4194304:ℚ) (9077551552719,9077551552728) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw76,pw127,![pw176,pw177,pw178,pw179]⟩

private def shift_00111111100 : Fin 3 → ℚ := ![(16196589/16777216:ℚ), (305871/524288:ℚ), (176009/262144:ℚ)]

private def mixed_00111111100 : ℚ := (81083/32768:ℚ)

private def form_00111111100 : CornerBilinear := cornerBilinearOf 0 shift_00111111100 mixed_00111111100

private theorem check_00111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111100) (cross:=mixed_00111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111100) (ps:=profiles) box_00111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw129,pw35,pw41] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_00111111101 : RayRectangle := box_0011111110.half true true

private def pw180 := cornerPower qLo qHi (76859/16777216:ℚ) (1962152793,1962152796) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1125435/16777216:ℚ) (138103863354,138103863361) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (16700357/16777216:ℚ) (9927487788044,9927487788047) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (15651781/16777216:ℚ) (8957847393889,8957847393898) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw76,pw42,![pw180,pw181,pw182,pw183]⟩

private def shift_00111111101 : Fin 3 → ℚ := ![(4099291/4194304:ℚ), (411121/524288:ℚ), (552593/524288:ℚ)]

private def mixed_00111111101 : ℚ := (291583/32768:ℚ)

private def form_00111111101 : CornerBilinear := cornerBilinearOf 0 shift_00111111101 mixed_00111111101

private theorem check_00111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111101) (cross:=mixed_00111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111101) (ps:=profiles) box_00111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw134,pw61,pw41] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_split box_0011111110 true check_00111111100 check_00111111101

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw184 := cornerPower qLo qHi (354595/33554432:ℚ) (7380515622,7380515626) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (1403171/33554432:ℚ) (65299284304,65299284309) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (32151261/33554432:ℚ) (9345358474064,9345358474071) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33199837/33554432:ℚ) (9833023518737,9833023518742) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw42,pw127,![pw184,pw185,pw186,pw187]⟩

private def shift_00111111110 : Fin 3 → ℚ := ![(2028711/2097152:ℚ), (644841/1048576:ℚ), (331355/524288:ℚ)]

private def mixed_00111111110 : ℚ := (15105/8192:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt35 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw77,pw35,pw35] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw188 := cornerPower qLo qHi (637/2097152:ℚ) (26601705,26601708) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (131709/2097152:ℚ) (124409103639,124409103646) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2030979/2097152:ℚ) (9504520847508,9504520847514) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw127,pw127,![pw188,pw189,pw190,pw190]⟩

private def pw191 := cornerPower qLo qHi (971/131072:ℚ) (4203094267,4203094270) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (5067/131072:ℚ) (57654064226,57654064231) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (130101/131072:ℚ) (9882838398152,9882838398156) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (126005/131072:ℚ) (9394248370312,9394248370319) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw127,pw42,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_001111111110 : Fin 3 → ℚ := ![(8216891/8388608:ℚ), (214715/262144:ℚ), (155399/262144:ℚ)]

private def mixed_001111111110 : ℚ := (12447/8192:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw195,pw35,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw196 := cornerPower qLo qHi (783/262144:ℚ) (996142096,996142099) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (13071/262144:ℚ) (86300344160,86300344165) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (257265/262144:ℚ) (9706618227681,9706618227686) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (253169/262144:ℚ) (9462817732514,9462817732521) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw127,pw159,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (26711/2097152:ℚ) (9921824404,9921824408) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (59479/2097152:ℚ) (35289135071,35289135075) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2037673/2097152:ℚ) (9554219860426,9554219860432) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2070441/2097152:ℚ) (9798879903675,9798879903680) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw42,pw159,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw205 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw205.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111110 : Fin 3 → ℚ := ![(16277059/16777216:ℚ), (214387/524288:ℚ), (189363/262144:ℚ)]

private def mixed_0011111111110 : ℚ := (17251/8192:ℚ)

private def form_0011111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111110 mixed_0011111111110

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111110) (cross:=mixed_0011111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111110) (ps:=profiles) box_0011111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw195,pw35,pw35] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def box_00111111111110 : RayRectangle := box_0011111111111.half false false

private def pw206 := cornerPower qLo qHi (7547/1048576:ℚ) (4015150573,4015150576) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (40315/1048576:ℚ) (57156663171,57156663176) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (1024645/1048576:ℚ) (9640696085056,9640696085061) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw159,pw159,![pw206,pw207,pw208,pw208]⟩

private def pw209 := cornerPower qLo qHi (435245/33554432:ℚ) (10212927333,10212927336) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (959533/33554432:ℚ) (35752735425,35752735429) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (33119187/33554432:ℚ) (9795190960590,9795190960594) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (32594899/33554432:ℚ) (9550565186508,9550565186514) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw159,pw42,![pw209,pw210,pw211,pw212]⟩

private def gap15Cap : ℚ := 4*(pw204.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw204 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111110 : Fin 3 → ℚ := ![(8077651/8388608:ℚ), (75475/262144:ℚ), (11507/131072:ℚ)]

private def mixed_00111111111110 : ℚ := (-45389/4096:ℚ)

private def form_00111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111110 mixed_00111111111110

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111110) (cross:=mixed_00111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111110) (ps:=profiles) box_00111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw35,pw35] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00111111111111 : RayRectangle := box_0011111111111.half false true

private def pw213 := cornerPower qLo qHi (663357/33554432:ℚ) (19916811683,19916811687) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (32891075/33554432:ℚ) (9688476380666,9688476380671) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw213,pw213,pw214,pw214]⟩

private def shift_00111111111111 : Fin 3 → ℚ := ![(16113859/16777216:ℚ), (2127/16384:ℚ), (26163/262144:ℚ)]

private def mixed_00111111111111 : ℚ := (-165/16:ℚ)

private def form_00111111111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111 mixed_00111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111) (cross:=mixed_00111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111) (ps:=profiles) box_00111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw35,pw35] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0011111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111 :=
  adaptiveCornerCheck_split box_0011111111111 false check_00111111111110 check_00111111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw215 := cornerPower qLo qHi (78455/16777216:ℚ) (2027122691,2027122694) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (33475977/16777216:ℚ) (29888900069643,29888900069866) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw215,pw215,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (1265245/4194304:ℚ) (1496409157116,1496409157138) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (831907/4194304:ℚ) (769890430963,769890430980) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (7123363/4194304:ℚ) (23151613901318,23151613901452) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw217,pw218,pw218,pw219]⟩

private def gap16Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw220 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(13952271/16777216:ℚ), (-484849/16777216:ℚ), (1239567/8388608:ℚ)]

private def mixed_010 : ℚ := (-2816009/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw33,pw96,pw220] (by decide +kernel) (gx:=gap16Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw221 := cornerPower qLo qHi (164291/8388608:ℚ) (19622909006,19622909010) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (4030013/8388608:ℚ) (3128773797325,3128773797352) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (12418621/8388608:ℚ) (18623075987368,18623075987449) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw221,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (6248345/33554432:ℚ) (696628634986,696628635001) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2140263/33554432:ℚ) (127503370913,127503370919) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (18917479/33554432:ℚ) (4032032488606,4032032488634) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (44083303/33554432:ℚ) (15411910161582,15411910161630) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw224,pw225,pw226,pw227]⟩

private def gap17Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw228 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(7487957/8388608:ℚ), (-103101/524288:ℚ), (1131605/4194304:ℚ)]

private def mixed_01100 : ℚ := (-1264241/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt19 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw95,pw19,pw228] (by decide +kernel) (gx:=gap17Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw229 := cornerPower qLo qHi (400863/16777216:ℚ) (26892327687,26892327691) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (12182049/16777216:ℚ) (6021309064619,6021309064643) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (20570657/16777216:ℚ) (13813826057328,13813826057361) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw229,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (3805743/33554432:ℚ) (317481490101,317481490112) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (388561/33554432:ℚ) (8532020223,8532020227) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (25554385/33554432:ℚ) (6494168750825,6494168750847) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (38137297/33554432:ℚ) (12249657402603,12249657402622) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw232,pw233,pw234,pw235]⟩

private def gap18Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(15757431/16777216:ℚ), (-1595671/4194304:ℚ), (956561/2097152:ℚ)]

private def mixed_0110100 : ℚ := (-931713/262144:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 0 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt28 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw117,pw102,pw236] (by decide +kernel) (gx:=gap18Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw237 := cornerPower qLo qHi (865745/33554432:ℚ) (30374498869,30374498873) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (28494383/33554432:ℚ) (7717604291133,7717604291149) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (36882991/33554432:ℚ) (11617275848844,11617275848858) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw237,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (67553/1048576:ℚ) (129533038427,129533038434) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2017/1048576:ℚ) (495917951,495917954) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (915487/1048576:ℚ) (8064362767962,8064362767977) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (1112095/1048576:ℚ) (10976985041204,10976985041214) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw17,pw76,![pw240,pw241,pw242,pw243]⟩

private def gap19Cap : ℚ := 4*(pw76.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(8166543/8388608:ℚ), (-916365/2097152:ℚ), (191527/262144:ℚ)]

private def mixed_011010100 : ℚ := (-1013483/131072:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 0 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt35 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw77,pw21,pw135] (by decide +kernel) (gx:=gap19Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def pw244 := cornerPower qLo qHi (3571441/33554432:ℚ) (287064719691,287064719701) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (622863/33554432:ℚ) (18024511842,18024511846) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (29982991/33554432:ℚ) (8366331280925,8366331280938) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (34177295/33554432:ℚ) (10295806130091,10295806130096) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw17,pw42,![pw244,pw245,pw246,pw247]⟩

private def shift_011010101 : Fin 3 → ℚ := ![(16113859/16777216:ℚ), (-202733/524288:ℚ), (546881/1048576:ℚ)]

private def mixed_011010101 : ℚ := (-454025/65536:ℚ)

private def form_011010101 : CornerBilinear := cornerBilinearOf 0 shift_011010101 mixed_011010101

private theorem check_011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101) (cross:=mixed_011010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101) (ps:=profiles) box_011010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt45 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw195,pw35,pw22] (by decide +kernel) (gx:=gap19Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_01101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw248 := cornerPower qLo qHi (3027063/16777216:ℚ) (662622024002,662622024017) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (1167241/16777216:ℚ) (146322737955,146322737962) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (13750153/16777216:ℚ) (7295240965413,7295240965432) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (17944457/16777216:ℚ) (11124933624922,11124933624933) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw248,pw249,pw250,pw251]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw77.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011 : Fin 3 → ℚ := ![(3922115/4194304:ℚ), (-385533/2097152:ℚ), (-1065857/2097152:ℚ)]

private def mixed_01101011 : ℚ := (457313/262144:ℚ)

private def form_01101011 : CornerBilinear := cornerBilinearOf 0 shift_01101011 mixed_01101011

private theorem check_01101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011) (cross:=mixed_01101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011) (ps:=profiles) box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt51 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw195,pw102,pw62] (by decide +kernel) (gx:=gap20Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw252 := cornerPower qLo qHi (10124463/33554432:ℚ) (1496995696245,1496995696267) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (6652753/33554432:ℚ) (769431554038,769431554054) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (23429969/33554432:ℚ) (5659530927627,5659530927652) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (40207185/33554432:ℚ) (13320017339307,13320017339335) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw252,pw253,pw254,pw255]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw60.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw256 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_011011 : Fin 3 → ℚ := ![(14793427/16777216:ℚ), (123967/4194304:ℚ), (-1217189/2097152:ℚ)]

private def mixed_011011 : ℚ := (688141/524288:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt55 pt49 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw117,pw36,pw52] (by decide +kernel) (gx:=gap21Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw257 := cornerPower qLo qHi (8859967/16777216:ℚ) (3635040453344,3635040453372) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (7917249/16777216:ℚ) (3041385469816,3041385469843) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (24694465/16777216:ℚ) (18453683595381,18453683595460) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw42,![pw257,pw258,pw258,pw259]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw260 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(445257/524288:ℚ), (793137/8388608:ℚ), (-184251/524288:ℚ)]

private def mixed_0111 : ℚ := (1869325/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt56 pt47 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw16,pw63,pw260] (by decide +kernel) (gx:=gap22Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw261 := cornerPower qLo qHi (376051/4194304:ℚ) (218720466669,218720466677) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1721101/4194304:ℚ) (2436978140815,2436978140841) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (6667507/4194304:ℚ) (20847722555507,20847722555613) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw261,pw262,pw263,pw261]⟩

private def pw264 := cornerPower qLo qHi (643275/16777216:ℚ) (56908980238,56908980243) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (24522549/16777216:ℚ) (18250479394590,18250479394667) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (7745333/16777216:ℚ) (2937379788847,2937379788874) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw264,pw264,pw265,pw266]⟩

private def pw267 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private def pw268 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(14572581/16777216:ℚ), (637615/2097152:ℚ), (5011735/8388608:ℚ)]

private def mixed_1000 : ℚ := (771595/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt58 pt16 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw63,pw267,pw268] (by decide +kernel) (gx:=gap0Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw269 := cornerPower qLo qHi (803005/33554432:ℚ) (26960356754,26960356758) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (7585603/33554432:ℚ) (947316193569,947316193587) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (42746045/33554432:ℚ) (14677515295162,14677515295203) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (17580221/33554432:ℚ) (3589719484078,3589719484106) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (277563/8388608:ℚ) (45054182331,45054182335) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (10208197/8388608:ℚ) (13649996605666,13649996605697) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (6013893/8388608:ℚ) (5900906148758,5900906148782) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw273,pw273,pw274,pw275]⟩

private def pw276 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw277 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(15216305/16777216:ℚ), (399273/1048576:ℚ), (1365853/2097152:ℚ)]

private def mixed_100100 : ℚ := (683955/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt60 pt25 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw276,pw277] (by decide +kernel) (gx:=gap4Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw278 := cornerPower qLo qHi (28191/33554432:ℚ) (133421821,133421824) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (4166113/33554432:ℚ) (366432599766,366432599777) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (37776927/33554432:ℚ) (12066704990961,12066704990979) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (25194015/33554432:ℚ) (6349615708120,6349615708142) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (3979/131072:ℚ) (39304780418,39304780423) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (143477/131072:ℚ) (11541047262677,11541047262691) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (110709/131072:ℚ) (7652079216617,7652079216634) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw282,pw282,pw283,pw284]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(15886147/16777216:ℚ), (1133467/2097152:ℚ), (461391/1048576:ℚ)]

private def mixed_10010100 : ℚ := (-41565/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt62 pt32 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw60,pw62,pw102] (by decide +kernel) (gx:=gap5Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw285 := cornerPower qLo qHi (10387/16777216:ℚ) (82238678,82238681) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1583251/16777216:ℚ) (237215899869,237215899878) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (17291117/16777216:ℚ) (10489819298957,10489819298963) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (14669677/16777216:ℚ) (8083468036049,8083468036064) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw17,pw127,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (521671/33554432:ℚ) (13609055801,13609055805) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1570247/33554432:ℚ) (78045078870,78045078875) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (34081337/33554432:ℚ) (10250027169638,10250027169643) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (30935609/33554432:ℚ) (8791535561201,8791535561212) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw76,pw127,![pw289,pw290,pw291,pw292]⟩

private def gap23Cap : ℚ := 4*(pw159.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101000 : Fin 3 → ℚ := ![(4099291/4194304:ℚ), (411121/524288:ℚ), (-29557/131072:ℚ)]

private def mixed_10010101000 : ℚ := (-274563/32768:ℚ)

private def form_10010101000 : CornerBilinear := cornerBilinearOf 0 shift_10010101000 mixed_10010101000

private theorem check_10010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101000) (cross:=mixed_10010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101000) (ps:=profiles) box_10010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt64 pt37 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw77,pw61,pw21] (by decide +kernel) (gx:=gap10Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw293 := cornerPower qLo qHi (224943/33554432:ℚ) (3587590112,3587590115) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2322095/33554432:ℚ) (145094078856,145094078863) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (35426641/33554432:ℚ) (10898671187383,10898671187392) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (29135185/33554432:ℚ) (7994492568645,7994492568660) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw17,pw76,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (972029/33554432:ℚ) (36493512426,36493512430) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (34679555/33554432:ℚ) (10536646445788,10536646445794) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (30485251/33554432:ℚ) (8589547340898,8589547340910) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw297,pw297,pw298,pw299]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw160.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101001 : Fin 3 → ℚ := ![(16451195/16777216:ℚ), (198467/262144:ℚ), (-172259/524288:ℚ)]

private def mixed_10010101001 : ℚ := (-246189/32768:ℚ)

private def form_10010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101001 mixed_10010101001

private theorem check_10010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101001) (cross:=mixed_10010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101001) (ps:=profiles) box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw77,pw22,pw21] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def box_1001010101000 : RayRectangle := box_100101010100.half true false

private def box_10010101010000 : RayRectangle := box_1001010101000.half true false

private def pw300 := cornerPower qLo qHi (260525/33554432:ℚ) (4527795960,4527795964) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2095533/33554432:ℚ) (123305763736,123305763743) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (33556051/33554432:ℚ) (10000764754562,10000764754565) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (31196755/33554432:ℚ) (8909453029669,8909453029679) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw76,pw204,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (211985/16777216:ℚ) (9796789744,9796789747) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (605201/16777216:ℚ) (51663520180,51663520185) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (16696303/16777216:ℚ) (9923668472807,9923668472811) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (16040943/16777216:ℚ) (9313417681610,9313417681617) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw127,pw204,![pw304,pw305,pw306,pw307]⟩

private def pw308 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap25Cap : ℚ := 4*(pw308.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw308 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010000 : Fin 3 → ℚ := ![(8216891/8388608:ℚ), (214715/262144:ℚ), (-112909/131072:ℚ)]

private def mixed_10010101010000 : ℚ := (-68587/4096:ℚ)

private def form_10010101010000 : CornerBilinear := cornerBilinearOf 0 shift_10010101010000 mixed_10010101010000

private theorem check_10010101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010000) (cross:=mixed_10010101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010000) (ps:=profiles) box_10010101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt68 pt40 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw195,pw61,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_10010101010001 : RayRectangle := box_1001010101000.half true true

private def pw309 := cornerPower qLo qHi (84965/8388608:ℚ) (6900360751,6900360755) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (478181/8388608:ℚ) (106696944231,106696944237) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (8434715/8388608:ℚ) (10087255544694,10087255544697) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (7779355/8388608:ℚ) (8873568919801,8873568919811) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw76,pw159,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (685913/33554432:ℚ) (21000817219,21000817223) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1210201/33554432:ℚ) (51649923017,51649923021) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33392807/33554432:ℚ) (9923763148338,9923763148341) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (31819943/33554432:ℚ) (9193181427083,9193181427091) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw127,pw159,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw317.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010001 : Fin 3 → ℚ := ![(1039647/1048576:ℚ), (543451/524288:ℚ), (-313479/131072:ℚ)]

private def mixed_10010101010001 : ℚ := (-11413/256:ℚ)

private def form_10010101010001 : CornerBilinear := cornerBilinearOf 0 shift_10010101010001 mixed_10010101010001

private theorem check_10010101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010001) (cross:=mixed_10010101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010001) (ps:=profiles) box_10010101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw61,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1001010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101000 :=
  adaptiveCornerCheck_split box_1001010101000 true check_10010101010000 check_10010101010001

private def box_1001010101001 : RayRectangle := box_100101010100.half true true

private def pw318 := cornerPower qLo qHi (948541/33554432:ℚ) (35105763875,35105763879) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (33654467/33554432:ℚ) (10047293281163,10047293281166) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (31557315/33554432:ℚ) (9073210617952,9073210617961) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw127,pw127,![pw318,pw318,pw319,pw320]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw205.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101001 : Fin 3 → ℚ := ![(16088695/16777216:ℚ), (64763/131072:ℚ), (-81301/262144:ℚ)]

private def mixed_1001010101001 : ℚ := (-80817/8192:ℚ)

private def form_1001010101001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101001 mixed_1001010101001

private theorem check_1001010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101001) (cross:=mixed_1001010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101001) (ps:=profiles) box_1001010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt65 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw61,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_split box_100101010100 true check_1001010101000 check_1001010101001

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def box_100101010101000 : RayRectangle := box_10010101010100.half true false

private def box_1001010101010000 : RayRectangle := box_100101010101000.half true false

private def pw321 := cornerPower qLo qHi (293121/33554432:ℚ) (5457993465,5457993468) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1210625/33554432:ℚ) (51678607136,51678607140) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (33392383/33554432:ℚ) (9923563435171,9923563435174) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (32212735/33554432:ℚ) (9373695297052,9373695297059) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw127,pw308,![pw321,pw322,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (490397/33554432:ℚ) (12338816655,12338816659) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (883613/33554432:ℚ) (31374085429,31374085433) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (33195107/33554432:ℚ) (9830803211059,9830803211063) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (32539747/33554432:ℚ) (9524964909828,9524964909835) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw159,pw308,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap28Cap : ℚ := 4*(pw329.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw329 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010000 : Fin 3 → ℚ := ![(8077651/8388608:ℚ), (75475/262144:ℚ), (-223/65536:ℚ)]

private def mixed_1001010101010000 : ℚ := (-10607/1024:ℚ)

private def form_1001010101010000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010000 mixed_1001010101010000

private theorem check_1001010101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010000) (cross:=mixed_1001010101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010000) (ps:=profiles) box_1001010101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt73 pt44 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw35,pw35] (by decide +kernel) (gx:=gap14Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1001010101010001 : RayRectangle := box_100101010101000.half true true

private def pw330 := cornerPower qLo qHi (548159/33554432:ℚ) (14720423590,14720423593) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (810303/33554432:ℚ) (27349743973,27349743977) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (33268417/33554432:ℚ) (9865236419344,9865236419348) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (32481985/33554432:ℚ) (9498180330430,9498180330437) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw159,pw204,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw334.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw334 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010001 : Fin 3 → ℚ := ![(8037109/8388608:ℚ), (-8219/262144:ℚ), (80861/65536:ℚ)]

private def mixed_1001010101010001 : ℚ := (73087/1024:ℚ)

private def form_1001010101010001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010001 mixed_1001010101010001

private theorem check_1001010101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010001) (cross:=mixed_1001010101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010001) (ps:=profiles) box_1001010101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt69 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw35,pw35] (by decide +kernel) (gx:=gap14Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_100101010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101000 :=
  adaptiveCornerCheck_split box_100101010101000 true check_1001010101010000 check_1001010101010001

private def box_100101010101001 : RayRectangle := box_10010101010100.half true true

private def box_1001010101010010 : RayRectangle := box_100101010101001.half false false

private def pw335 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (439171/33554432:ℚ) (10359323121,10359323124) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (963459/33554432:ℚ) (35984868896,35984868901) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (33377405/33554432:ℚ) (9916509425152,9916509425155) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (32328829/33554432:ℚ) (9427295855947,9427295855953) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw335,pw204,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (688661/33554432:ℚ) (21134326421,21134326425) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (950805/33554432:ℚ) (35238662568,35238662572) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (33390059/33554432:ℚ) (9922468807274,9922468807278) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (32079339/33554432:ℚ) (9312245791090,9312245791098) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw335,pw159,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-3/128:ℚ) pw344.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-3/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw344 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010010 : Fin 3 → ℚ := ![(16504573/16777216:ℚ), (51709/65536:ℚ), (-81059/131072:ℚ)]

private def mixed_1001010101010010 : ℚ := (12453/1024:ℚ)

private def form_1001010101010010 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010010 mixed_1001010101010010

private theorem check_1001010101010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010010) (cross:=mixed_1001010101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010010) (ps:=profiles) box_1001010101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw35,pw41] (by decide +kernel) (gx:=gap30Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1001010101010011 : RayRectangle := box_100101010101001.half false true

private def pw345 := cornerPower qLo qHi (345965/16777216:ℚ) (21293554254,21293554258) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (16693395/16777216:ℚ) (9920929150094,9920929150098) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (16169107/16777216:ℚ) (9431633833522,9431633833528) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw159,pw159,![pw345,pw345,pw346,pw347]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/128:ℚ) (-1/64:ℚ) pw205.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/128:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010011 : Fin 3 → ℚ := ![(7971707/8388608:ℚ), (-83635/131072:ℚ), (198739/131072:ℚ)]

private def mixed_1001010101010011 : ℚ := (105719/1024:ℚ)

private def form_1001010101010011 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010011 mixed_1001010101010011

private theorem check_1001010101010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010011) (cross:=mixed_1001010101010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010011) (ps:=profiles) box_1001010101010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw41] (by decide +kernel) (gx:=gap31Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_100101010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101001 :=
  adaptiveCornerCheck_split box_100101010101001 false check_1001010101010010 check_1001010101010011

private theorem check_10010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_split box_10010101010100 true check_100101010101000 check_100101010101001

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def box_100101010101010 : RayRectangle := box_10010101010101.half true false

private def box_1001010101010100 : RayRectangle := box_100101010101010.half false false

private def pw348 := cornerPower qLo qHi (68017/4194304:ℚ) (14549560367,14549560371) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (100785/4194304:ℚ) (27134840564,27134840568) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (4126287/4194304:ℚ) (9744196125303,9744196125308) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (4093519/4194304:ℚ) (9621834707906,9621834707912) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw204,pw42,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (83427/4194304:ℚ) (20110314117,20110314120) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (4143645/4194304:ℚ) (9809244877183,9809244877187) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (4078109/4194304:ℚ) (9564488590149,9564488590155) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw204,pw204,![pw352,pw352,pw353,pw354]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw317.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010100 : Fin 3 → ℚ := ![(16124189/16777216:ℚ), (22181/131072:ℚ), (-1287/65536:ℚ)]

private def mixed_1001010101010100 : ℚ := (-5183/512:ℚ)

private def form_1001010101010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010100 mixed_1001010101010100

private theorem check_1001010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010100) (cross:=mixed_1001010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010100) (ps:=profiles) box_1001010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt75 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw35] (by decide +kernel) (gx:=gap32Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1001010101010101 : RayRectangle := box_100101010101010.half false true

private def pw355 := cornerPower qLo qHi (398573/16777216:ℚ) (26649241617,26649241621) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (267501/16777216:ℚ) (14164366012,14164366016) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (16509715/16777216:ℚ) (9748469901161,9748469901166) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (16378643/16777216:ℚ) (9626088600491,9626088600496) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw42,pw204,![pw355,pw356,pw357,pw358]⟩

private def gap33Cap : ℚ := 4*(pw308.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw308 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010101 : Fin 3 → ℚ := ![(16113859/16777216:ℚ), (11851/131072:ℚ), (-2717/131072:ℚ)]

private def mixed_1001010101010101 : ℚ := (-10509/1024:ℚ)

private def form_1001010101010101 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010101 mixed_1001010101010101

private theorem check_1001010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010101) (cross:=mixed_1001010101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010101) (ps:=profiles) box_1001010101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt45 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw35] (by decide +kernel) (gx:=gap33Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_100101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_split box_100101010101010 false check_1001010101010100 check_1001010101010101

private def box_100101010101011 : RayRectangle := box_10010101010101.half true true

private def box_1001010101010110 : RayRectangle := box_100101010101011.half false false

private def box_10010101010101100 : RayRectangle := box_1001010101010110.half true false

private def pw359 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (304259/16777216:ℚ) (17371011636,17371011639) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (369795/16777216:ℚ) (23664608950,23664608953) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (16669565/16777216:ℚ) (9898491916375,9898491916379) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (16210813/16777216:ℚ) (9470221260913,9470221260919) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw159,pw359,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (732975/33554432:ℚ) (23330014966,23330014970) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (601903/33554432:ℚ) (17072668943,17072668946) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (33214673/33554432:ℚ) (9839988880831,9839988880836) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (32559313/33554432:ℚ) (9534044089664,9534044089670) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw204,pw359,![pw364,pw365,pw366,pw367]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw317.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101100 : Fin 3 → ℚ := ![(16132061/16777216:ℚ), (22215/131072:ℚ), (-5223/65536:ℚ)]

private def mixed_10010101010101100 : ℚ := (-325/32:ℚ)

private def form_10010101010101100 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101100 mixed_10010101010101100

private theorem check_10010101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101100) (cross:=mixed_10010101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101100) (ps:=profiles) box_10010101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw35] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_10010101010101101 : RayRectangle := box_1001010101010110.half true true

private def pw368 := cornerPower qLo qHi (801169/33554432:ℚ) (26862721100,26862721104) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (539025/33554432:ℚ) (14333551802,14333551806) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (33277551/33554432:ℚ) (9869529709413,9869529709417) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (32491119/33554432:ℚ) (9502413966907,9502413966913) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw204,pw159,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw372.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw372 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101101 : Fin 3 → ℚ := ![(2009839/2097152:ℚ), (-39039/131072:ℚ), (785/4096:ℚ)]

private def mixed_10010101010101101 : ℚ := (7609/256:ℚ)

private def form_10010101010101101 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101101 mixed_10010101010101101

private theorem check_10010101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101101) (cross:=mixed_10010101010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101101) (ps:=profiles) box_10010101010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt78 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw35] (by decide +kernel) (gx:=gap32Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_1001010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010110 :=
  adaptiveCornerCheck_split box_1001010101010110 true check_10010101010101100 check_10010101010101101

private def box_1001010101010111 : RayRectangle := box_100101010101011.half false true

private def pw373 := cornerPower qLo qHi (941683/33554432:ℚ) (34704325844,34704325848) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (417395/33554432:ℚ) (9557080509,9557080513) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (33137037/33554432:ℚ) (9803559677977,9803559677982) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (32612749/33554432:ℚ) (9558856172788,9558856172794) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw42,pw159,![pw373,pw374,pw375,pw376]⟩

private def shift_1001010101010111 : Fin 3 → ℚ := ![(16124607/16777216:ℚ), (6063/65536:ℚ), (-13465/131072:ℚ)]

private def mixed_1001010101010111 : ℚ := (-337/32:ℚ)

private def form_1001010101010111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010111 mixed_1001010101010111

private theorem check_1001010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010111) (cross:=mixed_1001010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010111) (ps:=profiles) box_1001010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt84 pt81 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw35] (by decide +kernel) (gx:=gap33Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_100101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_split box_100101010101011 false check_1001010101010110 check_1001010101010111

private theorem check_10010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 true check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def box_10010101010110 : RayRectangle := box_1001010101011.half false false

private def box_100101010101100 : RayRectangle := box_10010101010110.half true false

private def pw377 := cornerPower qLo qHi (412705/16777216:ℚ) (28162310151,28162310155) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (543777/16777216:ℚ) (43603046605,43603046610) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (16757727/16777216:ℚ) (9981594778513,9981594778516) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (15840223/16777216:ℚ) (9129385532065,9129385532074) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw127,pw335,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (953791/33554432:ℚ) (35414226506,35414226510) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (691647/33554432:ℚ) (21279752336,21279752340) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (33387073/33554432:ℚ) (9921062435987,9921062435991) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (32076353/33554432:ℚ) (9310871983250,9310871983258) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw159,pw335,![pw381,pw382,pw383,pw384]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw205.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101100 : Fin 3 → ℚ := ![(16847719/16777216:ℚ), (500855/262144:ℚ), (-253153/131072:ℚ)]

private def mixed_100101010101100 : ℚ := (-30591/512:ℚ)

private def form_100101010101100 : CornerBilinear := cornerBilinearOf 0 shift_100101010101100 mixed_100101010101100

private theorem check_100101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101100) (cross:=mixed_100101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101100) (ps:=profiles) box_100101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt86 pt78 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw128,pw35,pw41] (by decide +kernel) (gx:=gap14Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_100101010101101 : RayRectangle := box_10010101010110.half true true

private def pw385 := cornerPower qLo qHi (602605/16777216:ℚ) (51312717819,51312717824) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (340461/16777216:ℚ) (20759133426,20759133430) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (16698899/16777216:ℚ) (9926114128740,9926114128743) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (15912467/16777216:ℚ) (9195466988615,9195466988623) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw159,pw127,![pw385,pw386,pw387,pw388]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw344.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw344 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101101 : Fin 3 → ℚ := ![(16834165/16777216:ℚ), (518627/262144:ℚ), (-248635/131072:ℚ)]

private def mixed_100101010101101 : ℚ := (-4009/64:ℚ)

private def form_100101010101101 : CornerBilinear := cornerBilinearOf 0 shift_100101010101101 mixed_100101010101101

private theorem check_100101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101101) (cross:=mixed_100101010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101101) (ps:=profiles) box_100101010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt72 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw61,pw41] (by decide +kernel) (gx:=gap14Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_10010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_split box_10010101010110 true check_100101010101100 check_100101010101101

private def box_10010101010111 : RayRectangle := box_1001010101011.half false true

private def box_100101010101110 : RayRectangle := box_10010101010111.half false false

private def box_1001010101011100 : RayRectangle := box_100101010101110.half true false

private def box_10010101010111000 : RayRectangle := box_1001010101011100.half false false

private def pw389 := cornerPower qLo qHi (734997/33554432:ℚ) (23432103304,23432103308) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (603925/33554432:ℚ) (17163660555,17163660559) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (33343723/33554432:ℚ) (9900653378879,9900653378882) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (32426219/33554432:ℚ) (9472347728489,9472347728496) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw359,pw159,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (477857/16777216:ℚ) (35527461007,35527461011) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (281249/16777216:ℚ) (15335387841,15335387845) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (16692575/16777216:ℚ) (9920156764291,9920156764294) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (16102751/16777216:ℚ) (9370359557261,9370359557268) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw359,pw335,![pw393,pw394,pw395,pw396]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-3/256:ℚ) pw372.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-3/256:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw372 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010111000 : Fin 3 → ℚ := ![(4026897/4194304:ℚ), (-59819/65536:ℚ), (33787/131072:ℚ)]

private def mixed_10010101010111000 : ℚ := (5143/64:ℚ)

private def form_10010101010111000 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111000 mixed_10010101010111000

private theorem check_10010101010111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111000) (cross:=mixed_10010101010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111000) (ps:=profiles) box_10010101010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt87 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw41] (by decide +kernel) (gx:=gap38Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10010101010111001 : RayRectangle := box_1001010101011100.half false true

private def pw397 := cornerPower qLo qHi (59871/2097152:ℚ) (35658467975,35658467980) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (27103/2097152:ℚ) (10153597408,10153597411) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (2086433/2097152:ℚ) (9919110311128,9919110311131) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (2020897/2097152:ℚ) (9429848633055,9429848633062) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw204,pw335,![pw397,pw398,pw399,pw400]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (-3/256:ℚ) (-1/128:ℚ) pw317.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-3/256:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010111001 : Fin 3 → ℚ := ![(15901437/16777216:ℚ), (-16067/8192:ℚ), (102205/131072:ℚ)]

private def mixed_10010101010111001 : ℚ := (31975/256:ℚ)

private def form_10010101010111001 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111001 mixed_10010101010111001

private theorem check_10010101010111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111001) (cross:=mixed_10010101010111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111001) (ps:=profiles) box_10010101010111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt84 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw41] (by decide +kernel) (gx:=gap39Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_1001010101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011100 :=
  adaptiveCornerCheck_split box_1001010101011100 false check_10010101010111000 check_10010101010111001

private def box_1001010101011101 : RayRectangle := box_100101010101110.half true true

private def pw401 := cornerPower qLo qHi (76233/2097152:ℚ) (52295852415,52295852420) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (27081/2097152:ℚ) (10140537470,10140537473) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (2086455/2097152:ℚ) (9919276083170,9919276083174) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (2004535/2097152:ℚ) (9309126996295,9309126996303) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw204,pw127,![pw401,pw402,pw403,pw404]⟩

private def shift_1001010101011101 : Fin 3 → ℚ := ![(8315815/8388608:ℚ), (79023/65536:ℚ), (-141093/131072:ℚ)]

private def mixed_1001010101011101 : ℚ := (-10373/1024:ℚ)

private def form_1001010101011101 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011101 mixed_1001010101011101

private theorem check_1001010101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011101) (cross:=mixed_1001010101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011101) (ps:=profiles) box_1001010101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt88 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw35,pw41] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_100101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_split box_100101010101110 true check_1001010101011100 check_1001010101011101

private def box_100101010101111 : RayRectangle := box_10010101010111.half false true

private def box_1001010101011110 : RayRectangle := box_100101010101111.half false false

private def box_10010101010111100 : RayRectangle := box_1001010101011110.half true false

private def pw405 := cornerPower qLo qHi (108755/4194304:ℚ) (30613682011,30613682016) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (59603/4194304:ℚ) (11801937126,11801937130) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (4151085/4194304:ℚ) (9837175004701,9837175004705) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (4069165/4194304:ℚ) (9531262828248,9531262828255) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw308,pw159,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (255007/8388608:ℚ) (39390680303,39390680307) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (91167/8388608:ℚ) (7715567024,7715567027) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (8330209/8388608:ℚ) (9889884501725,9889884501729) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (8100833/8388608:ℚ) (9461753251816,9461753251822) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw308,pw335,![pw409,pw410,pw411,pw412]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw334.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw334 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010111100 : Fin 3 → ℚ := ![(16124723/16777216:ℚ), (-16893/65536:ℚ), (-12137/131072:ℚ)]

private def mixed_10010101010111100 : ℚ := (6779/512:ℚ)

private def form_10010101010111100 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111100 mixed_10010101010111100

private theorem check_10010101010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111100) (cross:=mixed_10010101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111100) (ps:=profiles) box_10010101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt91 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw35,pw35] (by decide +kernel) (gx:=gap40Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10010101010111101 : RayRectangle := box_1001010101011110.half true true

private def pw413 := cornerPower qLo qHi (1222429/33554432:ℚ) (52479518485,52479518490) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (304925/33554432:ℚ) (5810438852,5810438855) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (33380579/33554432:ℚ) (9918004091488,9918004091492) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (32200931/33554432:ℚ) (9368251713745,9368251713752) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw308,pw127,![pw413,pw414,pw415,pw416]⟩

private def shift_10010101010111101 : Fin 3 → ℚ := ![(8062063/8388608:ℚ), (-174729/65536:ℚ), (-5969/65536:ℚ)]

private def mixed_10010101010111101 : ℚ := (59391/512:ℚ)

private def form_10010101010111101 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111101 mixed_10010101010111101

private theorem check_10010101010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111101) (cross:=mixed_10010101010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111101) (ps:=profiles) box_10010101010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw35,pw41] (by decide +kernel) (gx:=gap40Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_1001010101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011110 :=
  adaptiveCornerCheck_split box_1001010101011110 true check_10010101010111100 check_10010101010111101

private def box_1001010101011111 : RayRectangle := box_100101010101111.half false true

private def pw417 := cornerPower qLo qHi (623509/16777216:ℚ) (54162450613,54162450618) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (99221/16777216:ℚ) (2941163875,2941163878) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (16677995/16777216:ℚ) (9906427074033,9906427074036) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (16153707/16777216:ℚ) (9417400074947,9417400074954) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw42,pw127,![pw417,pw418,pw419,pw420]⟩

private def gap41Cap : ℚ := 4*(pw329.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw329 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011111 : Fin 3 → ℚ := ![(4035217/4194304:ℚ), (-53161/65536:ℚ), (-43191/262144:ℚ)]

private def mixed_1001010101011111 : ℚ := (23527/512:ℚ)

private def form_1001010101011111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011111 mixed_1001010101011111

private theorem check_1001010101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011111) (cross:=mixed_1001010101011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011111) (ps:=profiles) box_1001010101011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt85 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw35,pw35] (by decide +kernel) (gx:=gap41Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_100101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_split box_100101010101111 false check_1001010101011110 check_1001010101011111

private theorem check_10010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_split box_10010101010111 false check_100101010101110 check_100101010101111

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 false check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw421 := cornerPower qLo qHi (757813/16777216:ℚ) (73786219332,73786219337) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (233525/16777216:ℚ) (11420812104,11420812107) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (17067979/16777216:ℚ) (10276076137145,10276076137150) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (15495115/16777216:ℚ) (8816151072962,8816151072973) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw127,pw76,![pw421,pw422,pw423,pw424]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(16085617/16777216:ℚ), (214145/524288:ℚ), (-39881/131072:ℚ)]

private def mixed_100101010110 : ℚ := (-116727/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt72 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw128,pw22,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def pw425 := cornerPower qLo qHi (1795/32768:ℚ) (100173145705,100173145711) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (259/32768:ℚ) (4657692447,4657692450) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (33021/32768:ℚ) (10122650173665,10122650173669) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (30461/32768:ℚ) (8907329751259,8907329751269) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw159,pw76,![pw425,pw426,pw427,pw428]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(2001749/2097152:ℚ), (17815/65536:ℚ), (-174367/524288:ℚ)]

private def mixed_1001010101110 : ℚ := (-65785/8192:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt97 pt88 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw61,pw41] (by decide +kernel) (gx:=gap14Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def box_10010101011110 : RayRectangle := box_1001010101111.half false false

private def pw429 := cornerPower qLo qHi (125919/2097152:ℚ) (115852939583,115852939590) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (11231/2097152:ℚ) (2513130090,2513130093) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (2102305/2097152:ℚ) (10038972756182,10038972756186) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (1954849/2097152:ℚ) (8946067831212,8946067831222) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw204,pw76,![pw429,pw430,pw431,pw432]⟩

private def shift_10010101011110 : Fin 3 → ℚ := ![(4125013/4194304:ℚ), (69665/32768:ℚ), (-216397/262144:ℚ)]

private def mixed_10010101011110 : ℚ := (-81053/2048:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 0 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt98 pt92 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw61,pw41] (by decide +kernel) (gx:=gap32Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half false true

private def box_100101010111110 : RayRectangle := box_10010101011111.half true false

private def pw433 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (1661609/33554432:ℚ) (85363766954,85363766960) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (350889/33554432:ℚ) (7258631545,7258631548) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (33465687/33554432:ℚ) (9958113237988,9958113237991) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (31630679/33554432:ℚ) (9106665387857,9106665387865) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw204,pw433,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower qLo qHi (865569/16777216:ℚ) (91094137273,91094137279) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (79137/16777216:ℚ) (2055123092,2055123095) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (16698079/16777216:ℚ) (9925341593974,9925341593977) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (15911647/16777216:ℚ) (9194715949473,9194715949481) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw42,pw433,![pw438,pw439,pw440,pw441]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw160.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111110 : Fin 3 → ℚ := ![(8249219/8388608:ℚ), (47065/32768:ℚ), (-27747/32768:ℚ)]

private def mixed_100101010111110 : ℚ := (-42239/2048:ℚ)

private def form_100101010111110 : CornerBilinear := cornerBilinearOf 0 shift_100101010111110 mixed_100101010111110

private theorem check_100101010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111110) (cross:=mixed_100101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111110) (ps:=profiles) box_100101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt100 pt96 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw35,pw41] (by decide +kernel) (gx:=gap33Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_100101010111111 : RayRectangle := box_10010101011111.half true true

private def pw442 := cornerPower qLo qHi (2203533/33554432:ℚ) (133528899712,133528899719) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (106381/33554432:ℚ) (1094862740,1094862743) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (33448051/33554432:ℚ) (9949796951388,9949796951392) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (31350899/33554432:ℚ) (8979326768096,8979326768105) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw42,pw76,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw446.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw446 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111111 : Fin 3 → ℚ := ![(16463263/16777216:ℚ), (419443/131072:ℚ), (-210251/262144:ℚ)]

private def mixed_100101010111111 : ℚ := (-29825/512:ℚ)

private def form_100101010111111 : CornerBilinear := cornerBilinearOf 0 shift_100101010111111 mixed_100101010111111

private theorem check_100101010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111111) (cross:=mixed_100101010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111111) (ps:=profiles) box_100101010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt99 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw160,pw61,pw41] (by decide +kernel) (gx:=gap33Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_10010101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 true check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 false check_10010101011110 check_10010101011111

private theorem check_100101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 false check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw447 := cornerPower qLo qHi (2235301/33554432:ℚ) (136592897020,136592897027) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (138149/33554432:ℚ) (1656635826,1656635829) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (35513435/33554432:ℚ) (10941022146879,10941022146888) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (29221979/33554432:ℚ) (8032272390062,8032272390077) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw76,pw17,![pw447,pw448,pw449,pw450]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw128.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010110 : Fin 3 → ℚ := ![(4197741/4194304:ℚ), (771081/1048576:ℚ), (-684287/1048576:ℚ)]

private def mixed_1001010110 : ℚ := (-469591/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt63 pt67 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw195,pw135,pw21] (by decide +kernel) (gx:=gap10Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw451 := cornerPower qLo qHi (3125379/33554432:ℚ) (232351692888,232351692897) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (20349/33554432:ℚ) (79588043,79588046) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (34623357/33554432:ℚ) (10509596723658,10509596723665) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (29380477/33554432:ℚ) (8101433106639,8101433106653) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw127,pw17,![pw451,pw452,pw453,pw454]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(16674227/16777216:ℚ), (81793/131072:ℚ), (-453829/524288:ℚ)]

private def mixed_10010101110 : ℚ := (-346481/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 0 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt103 pt97 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw160,pw22,pw21] (by decide +kernel) (gx:=gap12Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def pw455 := cornerPower qLo qHi (3942873/33554432:ℚ) (335802993889,335802993899) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (251431/33554432:ℚ) (4279863854,4279863857) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (33805863/33554432:ℚ) (10119024868783,10119024868786) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (29611559/33554432:ℚ) (8202657444303,8202657444317) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw42,pw17,![pw455,pw456,pw457,pw458]⟩

private def shift_10010101111 : Fin 3 → ℚ := ![(16313023/16777216:ℚ), (-2127/32768:ℚ), (-172691/262144:ℚ)]

private def mixed_10010101111 : ℚ := (-129587/32768:ℚ)

private def form_10010101111 : CornerBilinear := cornerBilinearOf 0 shift_10010101111 mixed_10010101111

private theorem check_10010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111) (cross:=mixed_10010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111) (ps:=profiles) box_10010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt104 pt102 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw160,pw22,pw21] (by decide +kernel) (gx:=gap13Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_1001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw459 := cornerPower qLo qHi (2010387/16777216:ℚ) (346379188886,346379188896) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (86765/16777216:ℚ) (2377830248,2377830251) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (18961133/16777216:ℚ) (12140368327865,12140368327884) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (12669677/16777216:ℚ) (6407770135832,6407770135854) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw459,pw460,pw461,pw462]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(9788817/8388608:ℚ), (728511/524288:ℚ), (-2768705/2097152:ℚ)]

private def mixed_10010110 : ℚ := (-1863707/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt61 pt63 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw77,pw20,pw51] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw463 := cornerPower qLo qHi (3374937/16777216:ℚ) (787310727274,787310727291) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (819367/16777216:ℚ) (83508658766,83508658772) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (17596583/16777216:ℚ) (10785048712343,10785048712351) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (13402279/16777216:ℚ) (7004881456741,7004881456760) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw463,pw464,pw465,pw466]⟩

private def shift_10010111 : Fin 3 → ℚ := ![(61099/65536:ℚ), (-511123/1048576:ℚ), (-709849/2097152:ℚ)]

private def mixed_10010111 : ℚ := (195149/262144:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 0 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt106 pt105 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw128,pw62,pw102] (by decide +kernel) (gx:=gap6Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def pw467 := cornerPower qLo qHi (5886491/16777216:ℚ) (1901334592287,1901334592311) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (2502117/16777216:ℚ) (489967780425,489967780438) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (19279333/16777216:ℚ) (12464863542446,12464863542467) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (10890725/16777216:ℚ) (5041514461585,5041514461612) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw467,pw468,pw469,pw470]⟩

private def pw471 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(7525225/8388608:ℚ), (1884641/4194304:ℚ), (-207201/1048576:ℚ)]

private def mixed_10011 : ℚ := (-2933553/2097152:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 0 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt59 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw60,pw471,pw19] (by decide +kernel) (gx:=gap3Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw472 := cornerPower qLo qHi (1550533/33554432:ℚ) (76497792035,76497792040) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (65558331/33554432:ℚ) (28908843472561,28908843472770) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw472,pw472,pw473,pw472]⟩

private def pw474 := cornerPower qLo qHi (10620185/16777216:ℚ) (4844464323338,4844464323365) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (6157031/16777216:ℚ) (2041685594069,2041685594094) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (22934247/16777216:ℚ) (16412766214873,16412766214930) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw42,pw0,![pw474,pw475,pw476,pw475]⟩

private def gap45Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw477 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(7235811/8388608:ℚ), (6904273/16777216:ℚ), (-269695/2097152:ℚ)]

private def mixed_101 : ℚ := (-4908447/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt109 pt108 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw118,pw477,pw96] (by decide +kernel) (gx:=gap45Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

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

private def pw478 := cornerPower qLo qHi (665235/16777216:ℚ) (60018764078,60018764083) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (140947/16777216:ℚ) (5130389069,5130389073) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (16111981/16777216:ℚ) (9378873871367,9378873871374) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (16636269/16777216:ℚ) (9867173343882,9867173343886) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw127,pw42,![pw478,pw479,pw480,pw481]⟩

private def pw482 := cornerPower qLo qHi (1612605/33554432:ℚ) (81408122234,81408122240) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (39741/33554432:ℚ) (229926826,229926829) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (32466115/33554432:ℚ) (9490826193732,9490826193739) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (32990403/33554432:ℚ) (9734890633924,9734890633929) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw127,pw159,![pw482,pw483,pw484,pw485]⟩

private def gap46Cap : ℚ := 4*(pw204.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw204 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000 : Fin 3 → ℚ := ![(16113859/16777216:ℚ), (-142825/524288:ℚ), (-8091/131072:ℚ)]

private def mixed_1100000000000 : ℚ := (-3809/8192:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt85 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw35,pw35] (by decide +kernel) (gx:=gap23Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def pw486 := cornerPower qLo qHi (1039615/16777216:ℚ) (121788765855,121788765862) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (8961/16777216:ℚ) (65076874,65076877) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (16261889/16777216:ℚ) (9517557206530,9517557206536) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw127,pw127,![pw486,pw487,pw488,pw488]⟩

private def shift_1100000000001 : Fin 3 → ℚ := ![(4035217/4194304:ℚ), (229/8192:ℚ), (-43191/262144:ℚ)]

private def mixed_1100000000001 : ℚ := (-80645/4096:ℚ)

private def form_1100000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000001 mixed_1100000000001

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001) (cross:=mixed_1100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001) (ps:=profiles) box_1100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt96 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw160,pw35,pw35] (by decide +kernel) (gx:=gap23Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw489 := cornerPower qLo qHi (2130709/33554432:ℚ) (126602440999,126602441005) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (33557/33554432:ℚ) (175859232,175859235) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (31423723/33554432:ℚ) (9012408037146,9012408037156) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (33520875/33554432:ℚ) (9984153799051,9984153799055) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw76,pw42,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (714803/8388608:ℚ) (201779482868,201779482877) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (71629/8388608:ℚ) (5264352558,5264352561) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (7935949/8388608:ℚ) (9158336942702,9158336942711) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (8198093/8388608:ℚ) (9642435327289,9642435327294) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw76,pw127,![pw493,pw494,pw495,pw496]⟩

private def shift_110000000001 : Fin 3 → ℚ := ![(16246985/16777216:ℚ), (-275951/524288:ℚ), (-244729/524288:ℚ)]

private def mixed_110000000001 : ℚ := (20257/16384:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw160,pw35,pw35] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def pw497 := cornerPower qLo qHi (808553/16777216:ℚ) (81768553118,81768553124) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (22121/16777216:ℚ) (272547684,272547687) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (16492951/16777216:ℚ) (9732785624088,9732785624092) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (16230807/16777216:ℚ) (9488740819076,9488740819082) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw159,pw127,![pw497,pw498,pw499,pw500]⟩

private def pw501 := cornerPower qLo qHi (625883/8388608:ℚ) (163469008587,163469008595) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (29477/8388608:ℚ) (1288767393,1288767396) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (8287013/8388608:ℚ) (9808725219258,9808725219263) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (7893797/8388608:ℚ) (9081356710209,9081356710218) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw159,pw76,![pw501,pw502,pw503,pw504]⟩

private def shift_1100000000100 : Fin 3 → ℚ := ![(16486713/16777216:ℚ), (-178033/262144:ℚ), (-432227/524288:ℚ)]

private def mixed_1100000000100 : ℚ := (70089/8192:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 0 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt102 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw160,pw35,pw41] (by decide +kernel) (gx:=gap46Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def pw505 := cornerPower qLo qHi (1438163/16777216:ℚ) (203697092394,203697092403) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (134701/16777216:ℚ) (4774746163,4774746166) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (16387629/16777216:ℚ) (9634460558142,9634460558147) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (15863341/16777216:ℚ) (9150512385228,9150512385237) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw127,pw76,![pw505,pw506,pw507,pw508]⟩

private def shift_1100000000101 : Fin 3 → ℚ := ![(8298995/8388608:ℚ), (-144655/131072:ℚ), (-112867/131072:ℚ)]

private def mixed_1100000000101 : ℚ := (44665/4096:ℚ)

private def form_1100000000101 : CornerBilinear := cornerBilinearOf 0 shift_1100000000101 mixed_1100000000101

private theorem check_1100000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101) (cross:=mixed_1100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101) (ps:=profiles) box_1100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt117 pt113 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw160,pw35,pw35] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw509 := cornerPower qLo qHi (3557949/33554432:ℚ) (285347794836,285347794846) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (636355/33554432:ℚ) (18647243536,18647243540) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (32093635/33554432:ℚ) (9318824174022,9318824174029) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw509,pw510,pw511,pw511]⟩

private def shift_110000000011 : Fin 3 → ℚ := ![(16373423/16777216:ℚ), (-354053/524288:ℚ), (-371167/524288:ℚ)]

private def mixed_110000000011 : ℚ := (98359/16384:ℚ)

private def form_110000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000011 mixed_110000000011

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011) (cross:=mixed_110000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011) (ps:=profiles) box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw160,pw35,pw35] (by decide +kernel) (gx:=gap24Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw512 := cornerPower qLo qHi (4795799/33554432:ℚ) (458018211357,458018211370) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1495657/33554432:ℚ) (72251324478,72251324483) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (30855785/33554432:ℚ) (8755607767906,8755607767917) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (32952937/33554432:ℚ) (9717373805572,9717373805577) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw17,pw76,![pw512,pw513,pw514,pw515]⟩

private def gap47Cap : ℚ := 4*(pw127.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000001 : Fin 3 → ℚ := ![(16087239/16777216:ℚ), (-98039/262144:ℚ), (-290773/524288:ℚ)]

private def mixed_1100000001 : ℚ := (101441/32768:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt119 pt54 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw128,pw41,pw61] (by decide +kernel) (gx:=gap44Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def pw516 := cornerPower qLo qHi (4228555/33554432:ℚ) (375175481710,375175481721) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (490037/33554432:ℚ) (12324463283,12324463287) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (33520181/33554432:ℚ) (9983826178039,9983826178042) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (29850165/33554432:ℚ) (8307663621745,8307663621758) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw159,pw17,![pw516,pw517,pw518,pw519]⟩

private def shift_110000001000 : Fin 3 → ℚ := ![(16313023/16777216:ℚ), (-13043/65536:ℚ), (-172691/262144:ℚ)]

private def mixed_110000001000 : ℚ := (14317/16384:ℚ)

private def form_110000001000 : CornerBilinear := cornerBilinearOf 0 shift_110000001000 mixed_110000001000

private theorem check_110000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000) (cross:=mixed_110000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000) (ps:=profiles) box_110000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt105 pt117 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw160,pw61,pw41] (by decide +kernel) (gx:=gap46Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private def pw520 := cornerPower qLo qHi (4242309/33554432:ℚ) (377111472360,377111472372) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (1000571/33554432:ℚ) (38206439444,38206439448) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (33506427/33554432:ℚ) (9977334057997,9977334058000) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (30360699/33554432:ℚ) (8533991385064,8533991385076) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw127,pw17,![pw520,pw521,pw522,pw523]⟩

private def shift_110000001001 : Fin 3 → ℚ := ![(16730541/16777216:ℚ), (-234845/131072:ℚ), (-1035487/1048576:ℚ)]

private def mixed_110000001001 : ℚ := (2805/128:ℚ)

private def form_110000001001 : CornerBilinear := cornerBilinearOf 0 shift_110000001001 mixed_110000001001

private theorem check_110000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001) (cross:=mixed_110000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001) (ps:=profiles) box_110000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt121 pt118 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw160,pw35,pw41] (by decide +kernel) (gx:=gap27Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw524 := cornerPower qLo qHi (4852831/33554432:ℚ) (466681142184,466681142196) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (1438625/33554432:ℚ) (67933605403,67933605408) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (32895905/33554432:ℚ) (9690731461902,9690731461907) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (30798753/33554432:ℚ) (8729971642581,8729971642592) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw76,pw17,![pw524,pw525,pw526,pw527]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(16019597/16777216:ℚ), (-57109/131072:ℚ), (-97127/262144:ℚ)]

private def mixed_11000000101 : ℚ := (71101/32768:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt122 pt119 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw128,pw35,pw41] (by decide +kernel) (gx:=gap24Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw528 := cornerPower qLo qHi (6015159/33554432:ℚ) (655875014880,655875014895) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (2373449/33554432:ℚ) (150212719205,150212719212) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (31733577/33554432:ℚ) (9153664497104,9153664497112) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw528,pw529,pw530,pw530]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(15827521/16777216:ℚ), (-66199/262144:ℚ), (-80457/262144:ℚ)]

private def mixed_1100000011 : ℚ := (37761/32768:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt123 pt120 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw195,pw35,pw35] (by decide +kernel) (gx:=gap44Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw531 := cornerPower qLo qHi (8201193/33554432:ℚ) (1072023887941,1072023887960) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (4381719/33554432:ℚ) (396941168417,396941168429) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (29547543/33554432:ℚ) (8174569105630,8174569105644) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (33741847/33554432:ℚ) (10088671038843,10088671038846) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw531,pw532,pw533,pw534]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(3922115/4194304:ℚ), (-385533/2097152:ℚ), (-643217/2097152:ℚ)]

private def mixed_11000001 : ℚ := (296651/262144:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt124 pt55 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw134,pw41,pw34] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def pw535 := cornerPower qLo qHi (460227/2097152:ℚ) (903757807251,903757807268) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (129597/2097152:ℚ) (121262055411,121262055418) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (2161213/2097152:ℚ) (10488460686067,10488460686073) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (1702461/2097152:ℚ) (7185836102391,7185836102410) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw127,pw15,![pw535,pw536,pw537,pw538]⟩

private def shift_1100001000 : Fin 3 → ℚ := ![(61099/65536:ℚ), (269587/262144:ℚ), (-709849/2097152:ℚ)]

private def mixed_1100001000 : ℚ := (-157161/32768:ℚ)

private def form_1100001000 : CornerBilinear := cornerBilinearOf 0 shift_1100001000 mixed_1100001000

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000) (cross:=mixed_1100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000) (ps:=profiles) box_1100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt107 pt122 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw128,pw22,pw102] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw539 := cornerPower qLo qHi (7962455/33554432:ℚ) (1022985147518,1022985147537) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (2523305/33554432:ℚ) (165520051869,165520051876) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (33980585/33554432:ℚ) (10202042198722,10202042198726) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (27689129/33554432:ℚ) (7374792116418,7374792116436) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw76,pw15,![pw539,pw540,pw541,pw542]⟩

private def shift_1100001001 : Fin 3 → ℚ := ![(16278451/16777216:ℚ), (-97933/524288:ℚ), (-517935/1048576:ℚ)]

private def mixed_1100001001 : ℚ := (11699/65536:ℚ)

private def form_1100001001 : CornerBilinear := cornerBilinearOf 0 shift_1100001001 mixed_1100001001

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001001) (cross:=mixed_1100001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001001) (ps:=profiles) box_1100001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt126 pt123 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw195,pw61,pw21] (by decide +kernel) (gx:=gap24Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw543 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (1559921/8388608:ℚ) (695098790759,695098790774) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (537231/8388608:ℚ) (128322127837,128322127844) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (8401551/8388608:ℚ) (10024465829421,10024465829424) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (7352975/8388608:ℚ) (8115170535523,8115170535538) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw76,pw543,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (1799859/8388608:ℚ) (872026276741,872026276759) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (821581/8388608:ℚ) (251599752729,251599752739) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (8161613/8388608:ℚ) (9574517815124,9574517815129) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (7637325/8388608:ℚ) (8618167929511,8618167929522) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw17,pw543,![pw548,pw549,pw550,pw551]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw77.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001010 : Fin 3 → ℚ := ![(16265571/16777216:ℚ), (-64863/131072:ℚ), (-540853/1048576:ℚ)]

private def mixed_1100001010 : ℚ := (12661/4096:ℚ)

private def form_1100001010 : CornerBilinear := cornerBilinearOf 0 shift_1100001010 mixed_1100001010

private theorem check_1100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010) (cross:=mixed_1100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010) (ps:=profiles) box_1100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt128 pt124 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw77,pw61,pw41] (by decide +kernel) (gx:=gap44Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw552 := cornerPower qLo qHi (2090279/8388608:ℚ) (1105345089899,1105345089918) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (1055449/8388608:ℚ) (374225444151,374225444163) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (8395481/8388608:ℚ) (10012989112672,10012989112675) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (7346905/8388608:ℚ) (8104555111173,8104555111187) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw552,pw553,pw554,pw555]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw129.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001011 : Fin 3 → ℚ := ![(9174435/8388608:ℚ), (-1594449/1048576:ℚ), (-617643/524288:ℚ)]

private def mixed_1100001011 : ℚ := (561091/65536:ℚ)

private def form_1100001011 : CornerBilinear := cornerBilinearOf 0 shift_1100001011 mixed_1100001011

private theorem check_1100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011) (cross:=mixed_1100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011) (ps:=profiles) box_1100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt127 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw134,pw61,pw21] (by decide +kernel) (gx:=gap44Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw556 := cornerPower qLo qHi (10465795/33554432:ℚ) (1577772456290,1577772456312) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (6311421/33554432:ℚ) (707807509079,707807509094) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (31477245/33554432:ℚ) (9036749730041,9036749730050) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw556,pw557,pw558,pw558]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(15375403/16777216:ℚ), (-170237/2097152:ℚ), (-20635/131072:ℚ)]

private def mixed_11000011 : ℚ := (81355/262144:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt130 pt125 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw117,pw61,pw61] (by decide +kernel) (gx:=gap20Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw559 := cornerPower qLo qHi (12285457/33554432:ℚ) (2034173635078,2034173635103) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (8686063/33554432:ℚ) (1174202083046,1174202083066) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (25463279/33554432:ℚ) (6457510580322,6457510580343) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (38046191/33554432:ℚ) (12203308831099,12203308831118) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw559,pw560,pw561,pw562]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(14793427/16777216:ℚ), (123967/4194304:ℚ), (-8997/524288:ℚ)]

private def mixed_1100010 : ℚ := (-13927/524288:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt125 pt56 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw101,pw102,pw20] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw563 := cornerPower qLo qHi (7239051/16777216:ℚ) (2638931074448,2638931074475) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (5343861/16777216:ℚ) (1631127894070,1631127894093) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (13732469/16777216:ℚ) (7280375853434,7280375853453) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (17926773/16777216:ℚ) (11107561962120,11107561962131) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw563,pw564,pw565,pw566]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(7498423/8388608:ℚ), (38083/4194304:ℚ), (-239407/2097152:ℚ)]

private def mixed_1100011 : ℚ := (71957/524288:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw86,pw41,pw62] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw567 := cornerPower qLo qHi (12878605/33554432:ℚ) (2192017927611,2192017927636) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (5995763/33554432:ℚ) (652526168869,652526168884) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (37453043/33554432:ℚ) (11903144334919,11903144334936) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (22772979/33554432:ℚ) (5410073799908,5410073799933) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw76,pw7,![pw567,pw568,pw569,pw570]⟩

private def shift_11001000 : Fin 3 → ℚ := ![(7525225/8388608:ℚ), (-270963/1048576:ℚ), (-207201/1048576:ℚ)]

private def mixed_11001000 : ℚ := (53479/131072:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 0 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt108 pt127 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw129,pw62,pw36] (by decide +kernel) (gx:=gap47Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw571 := cornerPower qLo qHi (13963651/33554432:ℚ) (2491862601393,2491862601420) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (7007869/33554432:ℚ) (835537021423,835537021440) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (36367997/33554432:ℚ) (11361229474786,11361229474798) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (23785085/33554432:ℚ) (5796088228819,5796088228843) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw571,pw572,pw573,pw574]⟩

private def shift_11001001 : Fin 3 → ℚ := ![(13443187/16777216:ℚ), (334075/262144:ℚ), (-35461/4194304:ℚ)]

private def mixed_11001001 : ℚ := (-686385/262144:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 0 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt134 pt130 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw135,pw102] (by decide +kernel) (gx:=gap44Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def box_110010100 : RayRectangle := box_11001010.half false false

private def pw575 := cornerPower qLo qHi (11568153/33554432:ℚ) (1849171718548,1849171718572) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (5209063/33554432:ℚ) (522132516285,522132516299) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (34569191/33554432:ℚ) (10483549356795,10483549356801) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (26180583/33554432:ℚ) (6748195793803,6748195793823) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw17,pw103,![pw575,pw576,pw577,pw578]⟩

private def pw579 := cornerPower qLo qHi (589017/2097152:ℚ) (1336256666491,1336256666512) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (328487/2097152:ℚ) (529575776417,529575776431) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (2032423/2097152:ℚ) (9515233604979,9515233604985) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (1901351/2097152:ℚ) (8561146562928,8561146562940) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw543,pw15,![pw579,pw580,pw581,pw582]⟩

private def pw583 := cornerPower qLo qHi (6130751/16777216:ℚ) (2027890678530,2027890678555) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (3306433/16777216:ℚ) (762132676438,762132676454) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (16937921/16777216:ℚ) (10152244602417,10152244602421) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (13792193/16777216:ℚ) (7330624550588,7330624550607) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw543,pw103,![pw583,pw584,pw585,pw586]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw60.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010100 : Fin 3 → ℚ := ![(9217857/8388608:ℚ), (-377097/524288:ℚ), (-1849499/2097152:ℚ)]

private def mixed_110010100 : ℚ := (369807/131072:ℚ)

private def form_110010100 : CornerBilinear := cornerBilinearOf 0 shift_110010100 mixed_110010100

private theorem check_110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010100) (cross:=mixed_110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010100) (ps:=profiles) box_110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw117,pw61,pw21] (by decide +kernel) (gx:=gap48Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_110010101 : RayRectangle := box_11001010.half false true

private def pw587 := cornerPower qLo qHi (12696817/33554432:ℚ) (2143179773253,2143179773278) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (8274703/33554432:ℚ) (1087293517468,1087293517487) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (33440527/33554432:ℚ) (9946249776473,9946249776476) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (29246223/33554432:ℚ) (8042837096409,8042837096424) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw15,pw103,![pw587,pw588,pw589,pw590]⟩

private def shift_110010101 : Fin 3 → ℚ := ![(19789221/16777216:ℚ), (-1205363/1048576:ℚ), (-1279351/1048576:ℚ)]

private def mixed_110010101 : ℚ := (37/8:ℚ)

private def form_110010101 : CornerBilinear := cornerBilinearOf 0 shift_110010101 mixed_110010101

private theorem check_110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010101) (cross:=mixed_110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010101) (ps:=profiles) box_110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt138 pt131 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw60,pw61,pw41] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_split box_11001010 false check_110010100 check_110010101

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw591 := cornerPower qLo qHi (16083171/33554432:ℚ) (3117435741205,3117435741232) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (9082653/33554432:ℚ) (1260302707001,1260302707022) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (34248477/33554432:ℚ) (10329813750511,10329813750516) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (25859869/33554432:ℚ) (6617643718972,6617643718994) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw591,pw592,pw593,pw594]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw95.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001011 : Fin 3 → ℚ := ![(10551653/16777216:ℚ), (61579/32768:ℚ), (346255/1048576:ℚ)]

private def mixed_11001011 : ℚ := (-123857/32768:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt135 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw101,pw34,pw51] (by decide +kernel) (gx:=gap20Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw595 := cornerPower qLo qHi (16659157/33554432:ℚ) (3296232701800,3296232701828) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (12700971/33554432:ℚ) (2144291225427,2144291225452) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (29478187/33554432:ℚ) (8144177883184,8144177883198) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (33672491/33554432:ℚ) (10055823193169,10055823193172) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw7,pw103,![pw595,pw596,pw597,pw598]⟩

private def shift_1100110 : Fin 3 → ℚ := ![(7442853/8388608:ℚ), (82063/4194304:ℚ), (-183837/2097152:ℚ)]

private def mixed_1100110 : ℚ := (49967/524288:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt139 pt133 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw78,pw35,pw34] (by decide +kernel) (gx:=gap21Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def box_110011100 : RayRectangle := box_11001110.half false false

private def pw599 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (13703813/33554432:ℚ) (2418770494176,2418770494203) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (9364859/33554432:ℚ) (1322929423353,1322929423374) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (32433531/33554432:ℚ) (9475733402476,9475733402482) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (30336379/33554432:ℚ) (8523159071504,8523159071516) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw599,pw103,![pw600,pw601,pw602,pw603]⟩

private def pw604 := cornerPower qLo qHi (4090047/8388608:ℚ) (3202967704978,3202967705005) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (2725697/8388608:ℚ) (1683456015765,1683456015788) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (8492865/8388608:ℚ) (10197700356715,10197700356719) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (6920001/8388608:ℚ) (7370940433848,7370940433866) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw599,pw7,![pw604,pw605,pw606,pw607]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw60.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011100 : Fin 3 → ℚ := ![(27027193/16777216:ℚ), (-2148357/1048576:ℚ), (-2104559/1048576:ℚ)]

private def mixed_110011100 : ℚ := (729979/131072:ℚ)

private def form_110011100 : CornerBilinear := cornerBilinearOf 0 shift_110011100 mixed_110011100

private theorem check_110011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011100) (cross:=mixed_110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011100) (ps:=profiles) box_110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt140 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw86,pw61,pw102] (by decide +kernel) (gx:=gap52Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_110011101 : RayRectangle := box_11001110.half false true

private def pw608 := cornerPower qLo qHi (7349545/16777216:ℚ) (2703057134535,2703057134562) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (5233367/16777216:ℚ) (1577996828015,1577996828037) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (15719127/16777216:ℚ) (9019014308875,9019014308884) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw103,pw103,![pw608,pw609,pw610,pw610]⟩

private def pw611 := cornerPower qLo qHi (16886231/33554432:ℚ) (3367727749975,3367727750002) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (12473897/33554432:ℚ) (2083847583053,2083847583078) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (33445417/33554432:ℚ) (9948555104194,9948555104198) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (29251113/33554432:ℚ) (8044968612292,8044968612307) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw103,pw7,![pw611,pw612,pw613,pw614]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw256.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw256 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011101 : Fin 3 → ℚ := ![(23057423/16777216:ℚ), (-1354403/1048576:ℚ), (-2905393/2097152:ℚ)]

private def mixed_110011101 : ℚ := (234617/65536:ℚ)

private def form_110011101 : CornerBilinear := cornerBilinearOf 0 shift_110011101 mixed_110011101

private theorem check_110011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011101) (cross:=mixed_110011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011101) (ps:=profiles) box_110011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw95,pw61,pw21] (by decide +kernel) (gx:=gap53Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_split box_11001110 false check_110011100 check_110011101

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw615 := cornerPower qLo qHi (4707841/8388608:ℚ) (4002980251303,4002980251331) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (3680767/8388608:ℚ) (2710049173420,2710049173447) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (7875071/8388608:ℚ) (9047235277463,9047235277472) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw615,pw616,pw617,pw617]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(3663539/4194304:ℚ), (92283/2097152:ℚ), (-134791/2097152:ℚ)]

private def mixed_11001111 : ℚ := (7467/131072:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 0 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt145 pt141 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw68,pw35,pw61] (by decide +kernel) (gx:=gap51Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw618 := cornerPower qLo qHi (172153/262144:ℚ) (5135062165137,5135062165164) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (155527/262144:ℚ) (4371544573430,4371544573457) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (352135/262144:ℚ) (15964065055207,15964065055260) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw618,pw619,pw619,pw620]⟩

private def shift_11010 : Fin 3 → ℚ := ![(445257/524288:ℚ), (793137/8388608:ℚ), (-49331/1048576:ℚ)]

private def mixed_11010 : ℚ := (37989/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt133 pt57 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw40,pw36,pw228] (by decide +kernel) (gx:=gap22Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw621 := cornerPower qLo qHi (13169593/16777216:ℚ) (6813105095614,6813105095634) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (11996231/16777216:ℚ) (5876388055308,5876388055332) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (20384839/16777216:ℚ) (13616573694732,13616573694763) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw621,pw622,pw622,pw623]⟩

private def shift_11011 : Fin 3 → ℚ := ![(7129759/8388608:ℚ), (390733/4194304:ℚ), (-104309/2097152:ℚ)]

private def mixed_11011 : ℚ := (12415/524288:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt146 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw63,pw41,pw52] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw624 := cornerPower qLo qHi (23309343/33554432:ℚ) (5613418952908,5613418952932) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (14439393/33554432:ℚ) (2627757104775,2627757104802) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (43799521/33554432:ℚ) (15254958116824,15254958116870) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw624,pw625,pw626,pw625]⟩

private def pw627 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(7235811/8388608:ℚ), (-215213/2097152:ℚ), (-269695/2097152:ℚ)]

private def mixed_111000 : ℚ := (3803/32768:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt110 pt135 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw118,pw627,pw63] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw628 := cornerPower qLo qHi (25343597/33554432:ℚ) (6409470823949,6409470823971) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (16599443/33554432:ℚ) (3277525698428,3277525698456) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (41765267/33554432:ℚ) (14147348354332,14147348354368) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw628,pw629,pw630,pw629]⟩

private def shift_111001 : Fin 3 → ℚ := ![(14364043/16777216:ℚ), (-53817/1048576:ℚ), (-521175/4194304:ℚ)]

private def mixed_111001 : ℚ := (42633/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt149 pt140 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw277,pw16,pw87,pw277] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw631 := cornerPower qLo qHi (20737181/33554432:ℚ) (4663828400325,4663828400352) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (12817251/33554432:ℚ) (2175489513349,2175489513374) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (37983075/33554432:ℚ) (12171237716367,12171237716386) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (21205859/33554432:ℚ) (4831994688404,4831994688431) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw631,pw632,pw633,pw634]⟩

private def pw635 := cornerPower qLo qHi (11382115/16777216:ℚ) (5406779888257,5406779888282) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (7492253/16777216:ℚ) (2786716583696,2786716583723) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (17978013/16777216:ℚ) (11157924488992,11157924489004) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (11686557/16777216:ℚ) (5637779491677,5637779491702) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw103,pw3,![pw635,pw636,pw637,pw638]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100 : Fin 3 → ℚ := ![(6712229/16777216:ℚ), (1871035/1048576:ℚ), (124267/262144:ℚ)]

private def mixed_1110100 : ℚ := (-1223989/524288:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 0 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt151 pt145 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw68,pw62,pw51] (by decide +kernel) (gx:=gap50Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half true false

private def pw639 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (9208323/16777216:ℚ) (3864158199340,3864158199368) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (6520317/16777216:ℚ) (2235889119960,2235889119986) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (17006077/16777216:ℚ) (10217068568014,10217068568019) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (13860349/16777216:ℚ) (7388123188589,7388123188607) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw103,pw639,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower qLo qHi (9957359/16777216:ℚ) (4374072361816,4374072361844) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (7868433/16777216:ℚ) (3011717094021,3011717094048) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (16257041/16777216:ℚ) (9513060461795,9513060461801) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (15208465/16777216:ℚ) (8559056538506,8559056538518) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw7,pw639,![pw644,pw645,pw646,pw647]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(896849/524288:ℚ), (-3424469/2097152:ℚ), (-911511/524288:ℚ)]

private def mixed_111010100 : ℚ := (447061/131072:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt153 pt146 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw16,pw61,pw41] (by decide +kernel) (gx:=gap51Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half true true

private def pw648 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (20315973/33554432:ℚ) (4514578740557,4514578740584) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (13238459/33554432:ℚ) (2289886213065,2289886213091) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (34209979/33554432:ℚ) (10311415964733,10311415964738) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (25821371/33554432:ℚ) (6602035798636,6602035798657) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw103,pw648,![pw649,pw650,pw651,pw652]⟩

private def pw653 := cornerPower qLo qHi (20996459/33554432:ℚ) (4756588254398,4756588254424) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (16752277/33554432:ℚ) (3325483363656,3325483363684) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (33529493/33554432:ℚ) (9988222483899,9988222483902) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (29335189/33554432:ℚ) (8081649327357,8081649327371) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw7,pw648,![pw653,pw654,pw655,pw656]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw50.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010101 : Fin 3 → ℚ := ![(42023551/16777216:ℚ), (-3379597/1048576:ℚ), (-3303509/1048576:ℚ)]

private def mixed_111010101 : ℚ := (408793/65536:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt155 pt154 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw16,pw61,pw21] (by decide +kernel) (gx:=gap51Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 true check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw657 := cornerPower qLo qHi (1526539/2097152:ℚ) (6045034646808,6045034646831) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (1094901/2097152:ℚ) (3569737814411,3569737814439) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (2143477/2097152:ℚ) (10352365113286,10352365113291) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (1619189/2097152:ℚ) (6636779901557,6636779901579) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw657,pw658,pw659,pw660]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw268.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101011 : Fin 3 → ℚ := ![(-1977317/8388608:ℚ), (3158103/1048576:ℚ), (2588619/2097152:ℚ)]

private def mixed_11101011 : ℚ := (-244977/65536:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt152 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw112,pw34,pw51] (by decide +kernel) (gx:=gap51Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw661 := cornerPower qLo qHi (14661531/16777216:ℚ) (8076354754076,8076354754090) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (10504293/16777216:ℚ) (4760943325231,4760943325258) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (18892901/16777216:ℚ) (12071198434212,12071198434230) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw661,pw662,pw663,pw662]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011 : Fin 3 → ℚ := ![(3167665/4194304:ℚ), (1382927/4194304:ℚ), (-60045/2097152:ℚ)]

private def mixed_111011 : ℚ := (-146011/524288:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt150 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw96,pw236,pw277] (by decide +kernel) (gx:=gap21Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw664 := cornerPower qLo qHi (11317177/16777216:ℚ) (5357970008100,5357970008126) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (9654343/16777216:ℚ) (4164985394854,4164985394882) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (13848647/16777216:ℚ) (7378239210384,7378239210402) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (18042951/16777216:ℚ) (11221871164982,11221871164994) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw664,pw665,pw666,pw667]⟩

private def pw668 := cornerPower qLo qHi (12393099/16777216:ℚ) (6187483719080,6187483719103) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (10675573/16777216:ℚ) (4884570368947,4884570368974) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (14869877/16777216:ℚ) (8259012465158,8259012465171) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (16967029/16777216:ℚ) (10179910929776,10179910929781) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw3,pw648,![pw668,pw669,pw670,pw671]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111000 : Fin 3 → ℚ := ![(3579555/4194304:ℚ), (169155/2097152:ℚ), (-94445/2097152:ℚ)]

private def mixed_1111000 : ℚ := (13251/524288:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt156 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw96,pw35,pw34] (by decide +kernel) (gx:=gap54Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw672 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (22538917/33554432:ℚ) (5322207191715,5322207191741) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (17306971/33554432:ℚ) (3501689174025,3501689174053) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (34084187/33554432:ℚ) (10251385742285,10251385742290) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (27792731/33554432:ℚ) (7418574800731,7418574800749) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw7,pw672,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (22903329/33554432:ℚ) (5459236899348,5459236899373) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (19039711/33554432:ℚ) (4073402334540,4073402334568) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (31622623/33554432:ℚ) (9102989544806,9102989544815) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw648,pw648,![pw677,pw678,pw679,pw679]⟩

private def pw680 := cornerPower qLo qHi (749381/1048576:ℚ) (5871625563567,5871625563591) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (626875/1048576:ℚ) (4424755948989,4424755949016) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (1020091/1048576:ℚ) (9572872347272,9572872347277) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (954555/1048576:ℚ) (8616585147073,8616585147085) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw648,pw672,![pw680,pw681,pw682,pw683]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw268.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100100 : Fin 3 → ℚ := ![(37456617/16777216:ℚ), (-1116417/524288:ℚ), (-1178131/524288:ℚ)]

private def mixed_111100100 : ℚ := (465595/131072:ℚ)

private def form_111100100 : CornerBilinear := cornerBilinearOf 0 shift_111100100 mixed_111100100

private theorem check_111100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100100) (cross:=mixed_111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100100) (ps:=profiles) box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt161 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw268,pw61,pw41] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw684 := cornerPower qLo qHi (3132003/4194304:ℚ) (6294582731610,6294582731633) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (2635165/4194304:ℚ) (4787094547214,4787094547241) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (4208029/4194304:ℚ) (10051914265060,10051914265063) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (3683741/4194304:ℚ) (8140561642335,8140561642350) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw648,pw3,![pw684,pw685,pw686,pw687]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw33.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100101 : Fin 3 → ℚ := ![(14095169/4194304:ℚ), (-2063187/524288:ℚ), (-4076631/1048576:ℚ)]

private def mixed_111100101 : ℚ := (809875/131072:ℚ)

private def form_111100101 : CornerBilinear := cornerBilinearOf 0 shift_111100101 mixed_111100101

private theorem check_111100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100101) (cross:=mixed_111100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100101) (ps:=profiles) box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt157 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw96,pw61,pw21] (by decide +kernel) (gx:=gap59Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw688 := cornerPower qLo qHi (13467343/16777216:ℚ) (7058857083530,7058857083549) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (11698481/16777216:ℚ) (5646899432680,5646899432705) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (15892785/16777216:ℚ) (9177446468417,9177446468425) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw688,pw689,pw690,pw690]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(7078441/8388608:ℚ), (6039/65536:ℚ), (-38289/1048576:ℚ)]

private def mixed_11110011 : ℚ := (4207/262144:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt164 pt160 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw63,pw61,pw61] (by decide +kernel) (gx:=gap57Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw691 := cornerPower qLo qHi (30632451/33554432:ℚ) (8655376726476,8655376726487) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (28087805/33554432:ℚ) (7543797693226,7543797693244) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (36476413/33554432:ℚ) (11414956978882,11414956978895) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw691,pw692,pw692,pw693]⟩

private def shift_111101 : Fin 3 → ℚ := ![(1737553/2097152:ℚ), (237669/2097152:ℚ), (-127229/4194304:ℚ)]

private def mixed_111101 : ℚ := (7067/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt165 pt148 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw36,pw41,pw20] (by decide +kernel) (gx:=gap58Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw694 := cornerPower qLo qHi (7818391/8388608:ℚ) (8944245498354,8944245498364) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (5813097/8388608:ℚ) (5591695058532,5591695058557) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (8958825/8388608:ℚ) (11098604011999,11098604012010) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw648,pw0,![pw694,pw695,pw696,pw695]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(-3127859/8388608:ℚ), (2711529/1048576:ℚ), (2286137/2097152:ℚ)]

private def mixed_1111100 : ℚ := (-659551/262144:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 0 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt158 pt164 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw63,pw62,pw102] (by decide +kernel) (gx:=gap59Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw697 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (26670117/33554432:ℚ) (6949277607450,6949277607470) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (21564379/33554432:ℚ) (4962113542593,4962113542619) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (34147291/33554432:ℚ) (10281483945162,10281483945167) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (27855835/33554432:ℚ) (7445289688790,7445289688808) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw648,pw697,![pw698,pw699,pw700,pw701]⟩

private def pw702 := cornerPower qLo qHi (14003875/16777216:ℚ) (7509747674577,7509747674595) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (12210525/16777216:ℚ) (6043632718325,6043632718348) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (16404829/16777216:ℚ) (9650492716656,9650492716661) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (15356253/16777216:ℚ) (8691255979857,8691255979868) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw3,pw697,![pw702,pw703,pw704,pw705]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw18.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110100 : Fin 3 → ℚ := ![(26472679/8388608:ℚ), (-3136929/1048576:ℚ), (-1635331/524288:ℚ)]

private def mixed_111110100 : ℚ := (541029/131072:ℚ)

private def form_111110100 : CornerBilinear := cornerBilinearOf 0 shift_111110100 mixed_111110100

private theorem check_111110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110100) (cross:=mixed_111110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110100) (ps:=profiles) box_111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt168 pt165 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw18,pw61,pw41] (by decide +kernel) (gx:=gap57Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw706 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (28544139/33554432:ℚ) (7738974530841,7738974530857) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (21787509/33554432:ℚ) (5043737410618,5043737410644) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (34370421/33554432:ℚ) (10388169341542,10388169341548) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (25981813/33554432:ℚ) (6667172161681,6667172161702) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw648,pw706,![pw707,pw708,pw709,pw710]⟩

private def pw711 := cornerPower qLo qHi (29080057/33554432:ℚ) (7970530523832,7970530523847) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (25445895/33554432:ℚ) (6450524513005,6450524513027) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (33834503/33554432:ℚ) (10132615706538,10132615706542) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (29640199/33554432:ℚ) (8215235344053,8215235344067) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw3,pw706,![pw711,pw712,pw713,pw714]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw19.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110101 : Fin 3 → ℚ := ![(73269025/16777216:ℚ), (-1207847/262144:ℚ), (-4834021/1048576:ℚ)]

private def mixed_111110101 : ℚ := (801715/131072:ℚ)

private def form_111110101 : CornerBilinear := cornerBilinearOf 0 shift_111110101 mixed_111110101

private theorem check_111110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110101) (cross:=mixed_111110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110101) (ps:=profiles) box_111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt170 pt169 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw277,pw61,pw21] (by decide +kernel) (gx:=gap57Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw715 := cornerPower qLo qHi (32671449/33554432:ℚ) (9586139926762,9586139926768) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (26048807/33554432:ℚ) (6694440232026,6694440232047) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (34437415/33554432:ℚ) (10420280540557,10420280540563) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw715,pw716,pw717,pw716]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw51.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111011 : Fin 3 → ℚ := ![(-20150203/16777216:ℚ), (7595003/2097152:ℚ), (1838781/1048576:ℚ)]

private def mixed_11111011 : ℚ := (-861967/262144:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt170 pt167 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw277,pw34,pw102] (by decide +kernel) (gx:=gap57Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw718 := cornerPower qLo qHi (32775511/33554432:ℚ) (9634578433161,9634578433166) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (30139049/33554432:ℚ) (8435454713111,8435454713123) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (34333353/33554432:ℚ) (10370417832412,10370417832417) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw0,pw706,![pw718,pw719,pw719,pw720]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw18.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111110 : Fin 3 → ℚ := ![(13849649/16777216:ℚ), (482673/4194304:ℚ), (-3447/131072:ℚ)]

private def mixed_1111110 : ℚ := (2311/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 0 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt171 pt166 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw102,pw61,pw34] (by decide +kernel) (gx:=gap58Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw721 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (30807619/33554432:ℚ) (8733955125705,8733955125716) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (25815485/33554432:ℚ) (6599650686129,6599650686150) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (34204093/33554432:ℚ) (10308604174665,10308604174671) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (27912637/33554432:ℚ) (7469366940101,7469366940119) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw3,pw721,![pw722,pw723,pw724,pw725]⟩

private def pw726 := cornerPower qLo qHi (7734163/8388608:ℚ) (8792005361891,8792005361901) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (6945901/8388608:ℚ) (7414713847149,7414713847167) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (7994477/8388608:ℚ) (9265621018685,9265621018693) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw706,pw706,![pw726,pw727,pw728,pw728]⟩

private def pw729 := cornerPower qLo qHi (32007469/33554432:ℚ) (9279200400156,9279200400164) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (28809939/33554432:ℚ) (7853504762753,7853504762769) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (33004243/33554432:ℚ) (9741364322741,9741364322746) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (30907091/33554432:ℚ) (8778693728836,8778693728846) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw706,pw721,![pw729,pw730,pw731,pw732]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw51.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(78189177/16777216:ℚ), (-8953873/2097152:ℚ), (-72179/16384:ℚ)]

private def mixed_111111100 : ℚ := (656745/131072:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt174 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw51,pw61,pw41] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw733 := cornerPower qLo qHi (33094469/33554432:ℚ) (9783606635478,9783606635482) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (29820091/33554432:ℚ) (8294401459329,8294401459342) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (34014395/33554432:ℚ) (10218135560567,10218135560572) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw706,pw0,![pw733,pw734,pw735,pw734]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw21.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(91040847/16777216:ℚ), (-2688787/524288:ℚ), (-2738117/524288:ℚ)]

private def mixed_111111101 : ℚ := (388415/65536:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt172 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw102,pw61,pw21] (by decide +kernel) (gx:=gap65Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw736 := cornerPower qLo qHi (4364535/4194304:ℚ) (10650870454121,10650870454129) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (4024073/4194304:ℚ) (9364403079861,9364403079868) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw736,pw737,pw737,pw737]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(1831581/2097152:ℚ), (138957/2097152:ℚ), (-180001/2097152:ℚ)]

private def mixed_11111111 : ℚ := (2131/32768:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 0 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt175 pt177 pt173 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw41,pw61,pw61] (by decide +kernel) (gx:=gap64Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_1111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 4 → Fin 4 → ℚ := ![![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 4 → Fin 3 → ℚ := ![![(54877007/500000000:ℚ), (436074371/1000000000:ℚ), (90834323/200000000:ℚ)], ![(109956807/1000000000:ℚ), (84169423/200000000:ℚ), (234598039/500000000:ℚ)], ![(9198907/100000000:ℚ), (219514951/500000000:ℚ), (117245257/250000000:ℚ)], ![(46012109/500000000:ℚ), (5312201/12500000:ℚ), (241499851/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 4, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip111111Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 4 → Fin 4 → ℚ := ![![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)]]
      let A : Fin 4 → Fin 3 → ℚ := ![![(54877007/500000000:ℚ), (436074371/1000000000:ℚ), (90834323/200000000:ℚ)], ![(109956807/1000000000:ℚ), (84169423/200000000:ℚ), (234598039/500000000:ℚ)], ![(9198907/100000000:ℚ), (219514951/500000000:ℚ), (117245257/250000000:ℚ)], ![(46012109/500000000:ℚ), (5312201/12500000:ℚ), (241499851/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 4,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip111111Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

