-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T00:55:27.07958+00:00
-- url     : https://prove2.me/submissions/79800d85-fcce-4ee6-b63f-3aa72ae76580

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

namespace HlawkaSeamThinStrip110110Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)],![(48119677/200000000:ℚ), (155066151/500000000:ℚ), (449269313/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)],![(60310231/250000000:ℚ), (294478577/1000000000:ℚ), (464280499/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)],![(108157369/500000000:ℚ), (334837251/1000000000:ℚ), (448848011/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)],![(109013427/500000000:ℚ), (317015587/1000000000:ℚ), (464957559/1000000000:ℚ)]⟩,
  ⟨![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)],![(42492589/200000000:ℚ), (337638261/1000000000:ℚ), (224949397/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)],![(6906031/31250000:ℚ), (312540449/1000000000:ℚ), (466466559/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)],![(55277779/250000000:ℚ), (292895779/1000000000:ℚ), (97198621/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (117/400:ℚ), (3/16:ℚ), (3/100:ℚ)],![(214822507/1000000000:ℚ), (159355633/500000000:ℚ), (466466227/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)],![(39650867/200000000:ℚ), (79639913/250000000:ℚ), (483186013/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)],![(99227469/500000000:ℚ), (315577701/1000000000:ℚ), (485967361/1000000000:ℚ)]⟩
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (13567137/33554432:ℚ) (2380646885235,2380646885261) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (53541727/33554432:ℚ) (20972790880729,20972790880837) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (7140335/33554432:ℚ) (860707493936,860707493953) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (43191313/33554432:ℚ) (14920576877169,14920576877212) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (23917551/33554432:ℚ) (5847334232434,5847334232458) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (6044403/33554432:ℚ) (660936132603,660936132619) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (27510029/33554432:ℚ) (7299329487028,7299329487046) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (39598835/33554432:ℚ) (13002005424433,13002005424459) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (145763/8388608:ℚ) (16232988307,16232988311) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4048541/8388608:ℚ) (3151603406585,3151603406613) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (4340067/8388608:ℚ) (3518795987077,3518795987105) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (8534371/8388608:ℚ) (10276804242829,10276804242834) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(11898917/16777216:ℚ), (1398173/2097152:ℚ), (2927257/8388608:ℚ)]

private def mixed_000 : ℚ := (965451/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 0 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw21 := cornerPower qLo qHi (2217407/16777216:ℚ) (404591638893,404591638905) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (18754113/16777216:ℚ) (11930953372905,11930953372922) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (14800319/16777216:ℚ) (8197863115131,8197863115145) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (3819863/33554432:ℚ) (319350464802,319350464812) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (29734569/33554432:ℚ) (8256730356309,8256730356322) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (20597079/33554432:ℚ) (4613986299529,4613986299556) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw26]⟩

private def pw27 := cornerPower qLo qHi (1475909/33554432:ℚ) (70745159925,70745159931) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (23689915/33554432:ℚ) (5759373484282,5759373484306) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (26641733/33554432:ℚ) (6937559105325,6937559105345) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (18253125/33554432:ℚ) (3809919884340,3809919884368) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(13311833/16777216:ℚ), (2895635/4194304:ℚ), (2211917/4194304:ℚ)]

private def mixed_00100 : ℚ := (361567/2097152:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw37 := cornerPower qLo qHi (201857/2097152:ℚ) (244764912777,244764912786) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2157439/2097152:ℚ) (10459446315889,10459446315895) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (2036865/2097152:ℚ) (9548215859948,9548215859954) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (587413/33554432:ℚ) (16425849270,16425849274) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (20384107/33554432:ℚ) (4538599574218,4538599574245) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29947541/33554432:ℚ) (8350658534776,8350658534789) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (17364629/33554432:ℚ) (3520197104868,3520197104896) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(1768805/2097152:ℚ), (6062915/8388608:ℚ), (762631/1048576:ℚ)]

private def mixed_001010 : ℚ := (158303/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw50 := cornerPower qLo qHi (497113/16777216:ℚ) (37823145184,37823145189) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (16280103/16777216:ℚ) (9534458543208,9534458543214) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (17274329/16777216:ℚ) (10473681676588,10473681676594) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw50,pw51,pw52,pw50]⟩

private def pw53 := cornerPower qLo qHi (176339/33554432:ℚ) (2439125068,2439125071) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (16953555/33554432:ℚ) (3389033607022,3389033607050) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (33378093/33554432:ℚ) (9916833403740,9916833403744) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (16600877/33554432:ℚ) (3277974476580,3277974476608) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw53,pw54,pw55,pw56]⟩

private def gap4Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(1928789/2097152:ℚ), (7218043/8388608:ℚ), (1402567/1048576:ℚ)]

private def mixed_001011 : ℚ := (735867/524288:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw57,pw57,pw58] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw59 := cornerPower qLo qHi (562163/33554432:ℚ) (15320914730,15320914733) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (8950771/33554432:ℚ) (1231421549498,1231421549518) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (24603661/33554432:ℚ) (6115416687796,6115416687819) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32992269/33554432:ℚ) (9735763366670,9735763366675) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw59,pw60,pw61,pw62]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(7534919/8388608:ℚ), (7549275/8388608:ℚ), (3049089/4194304:ℚ)]

private def mixed_00110 : ℚ := (1198739/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 0 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw35,pw63,pw57] (by decide +kernel) (gx:=gap5Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw64 := cornerPower qLo qHi (41623/4194304:ℚ) (6680401735,6680401738) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2055529/4194304:ℚ) (3229085803386,3229085803413) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (3187351/4194304:ℚ) (6471797214968,6471797214989) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw64,pw65,pw66,pw66]⟩

private def pw67 := cornerPower qLo qHi (364165/16777216:ℚ) (23096118241,23096118245) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (4558469/16777216:ℚ) (1267851269607,1267851269627) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (16413051/16777216:ℚ) (9658159936173,9658159936178) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (12218747/16777216:ℚ) (6050083995559,6050083995583) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw67,pw68,pw69,pw70]⟩

private def gap6Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(15496895/16777216:ℚ), (3642313/4194304:ℚ), (930981/1048576:ℚ)]

private def mixed_001110 : ℚ := (295467/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 0 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw19,pw48,pw72] (by decide +kernel) (gx:=gap2Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw73 := cornerPower qLo qHi (42857/33554432:ℚ) (259148938,259148941) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (12625769/33554432:ℚ) (2124202986864,2124202986889) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (29317271/33554432:ℚ) (8073826891049,8073826891064) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (25122967/33554432:ℚ) (6321258569278,6321258569300) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (1747347/33554432:ℚ) (92449701617,92449701623) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (5941651/33554432:ℚ) (643216875645,643216875660) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (27612781/33554432:ℚ) (7342588353159,7342588353177) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (31807085/33554432:ℚ) (9187294244400,9187294244408) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw31,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(13844685/16777216:ℚ), (1680471/4194304:ℚ), (28499/65536:ℚ)]

private def mixed_0011110 : ℚ := (-809343/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 0 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw16,pw81,pw48] (by decide +kernel) (gx:=gap6Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw82 := cornerPower qLo qHi (123465/8388608:ℚ) (12477202727,12477202730) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2220617/8388608:ℚ) (1216561041544,1216561041565) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (7216567/8388608:ℚ) (7877855965802,7877855965818) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw82,pw83,pw84,pw84]⟩

private def pw85 := cornerPower qLo qHi (1618775/33554432:ℚ) (81902352533,81902352539) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (5813079/33554432:ℚ) (621296401756,621296401771) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31935657/33554432:ℚ) (9246225000846,9246225000854) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (27741353/33554432:ℚ) (7396850265104,7396850265122) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw31,pw7,![pw85,pw86,pw87,pw88]⟩

private def shift_00111110 : Fin 3 → ℚ := ![(3566999/4194304:ℚ), (1206707/2097152:ℚ), (532795/2097152:ℚ)]

private def mixed_00111110 : ℚ := (-219721/131072:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 0 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw17,pw48,pw81] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def pw89 := cornerPower qLo qHi (2969383/33554432:ℚ) (214240644887,214240644895) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (30585049/33554432:ℚ) (8634157808315,8634157808327) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw89,pw89,pw90,pw90]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(13807833/16777216:ℚ), (46659/131072:ℚ), (218779/524288:ℚ)]

private def mixed_00111111 : ℚ := (-97121/262144:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw92,pw93,pw93] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw94 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw94,pw94,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (9606153/33554432:ℚ) (1377360893328,1377360893350) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (7171063/33554432:ℚ) (866585584183,866585584201) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (57502711/33554432:ℚ) (23484625382640,23484625382778) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw96,pw97,pw97,pw98]⟩

private def gap7Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(11898917/16777216:ℚ), (2618951/16777216:ℚ), (2927257/8388608:ℚ)]

private def mixed_010 : ℚ := (-992265/2097152:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw100,pw58,pw101] (by decide +kernel) (gx:=gap7Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw102 := cornerPower qLo qHi (514641/8388608:ℚ) (119875770069,119875770075) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (3679663/8388608:ℚ) (2708760957069,2708760957096) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (12068271/8388608:ℚ) (17797253864395,17797253864467) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw102,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (754671/2097152:ℚ) (1979151923381,1979151923405) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (293905/2097152:ℚ) (443973094164,443973094176) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1342481/2097152:ℚ) (4931264222824,4931264222851) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (2391057/2097152:ℚ) (12310607824120,12310607824140) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw105,pw106,pw107,pw108]⟩

private def gap8Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(13807833/16777216:ℚ), (-716745/8388608:ℚ), (4836173/8388608:ℚ)]

private def mixed_0110 : ℚ := (-6463737/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt18 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw16,pw110,pw111] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw112 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw112,pw113,pw113,pw114]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(2692115/4194304:ℚ), (580657/2097152:ℚ), (-3109173/8388608:ℚ)]

private def mixed_0111 : ℚ := (1481609/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw115,pw116,pw117] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw118 := cornerPower qLo qHi (182441/33554432:ℚ) (2574248197,2574248200) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (25348265/33554432:ℚ) (6411342053876,6411342053898) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (41760599/33554432:ℚ) (14144842271469,14144842271505) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw118,pw119,pw120,pw118]⟩

private def pw121 := cornerPower qLo qHi (709141/8388608:ℚ) (199252099857,199252099865) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2806293/8388608:ℚ) (1763031884725,1763031884748) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (9776619/8388608:ℚ) (12746709532610,12746709532634) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3485163/8388608:ℚ) (2485360649705,2485360649731) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw121,pw122,pw123,pw124]⟩

private def gap10Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(1928789/2097152:ℚ), (7218043/8388608:ℚ), (50521/4194304:ℚ)]

private def mixed_10000 : ℚ := (-741779/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 0 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt24 pt10 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw48,pw125,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw126 := cornerPower qLo qHi (455321/8388608:ℚ) (98726214043,98726214050) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (4649625/8388608:ℚ) (3924809061341,3924809061369) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (12127591/8388608:ℚ) (17936105681797,17936105681870) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw126,pw127,pw128,pw126]⟩

private def pw129 := cornerPower qLo qHi (6129513/33554432:ℚ) (675747226101,675747226116) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (44202135/33554432:ℚ) (15477808867089,15477808867138) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (10647703/33554432:ℚ) (1621458217270,1621458217293) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw129,pw129,pw130,pw131]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(1014599/1048576:ℚ), (7388591/8388608:ℚ), (-752751/4194304:ℚ)]

private def mixed_10001 : ℚ := (-827053/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 0 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw72,pw111,pw133] (by decide +kernel) (gx:=gap1Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half true false

private def pw134 := cornerPower qLo qHi (1021491/33554432:ℚ) (39480263553,39480263558) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (15701555/33554432:ℚ) (3001013250928,3001013250956) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (34630093/33554432:ℚ) (10512837601480,10512837601487) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (15755725/33554432:ℚ) (3017439593360,3017439593387) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (2041333/33554432:ℚ) (118289304190,118289304196) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (8332789/33554432:ℚ) (1099415530154,1099415530173) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (33610251/33554432:ℚ) (10026379244854,10026379244857) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (23124491/33554432:ℚ) (5543025714126,5543025714151) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw44,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw142.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw142 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw144 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_10010000 : Fin 3 → ℚ := ![(15496895/16777216:ℚ), (3642313/4194304:ℚ), (-366139/524288:ℚ)]

private def mixed_10010000 : ℚ := (-467851/262144:ℚ)

private def form_10010000 : CornerBilinear := cornerBilinearOf 0 shift_10010000 mixed_10010000

private theorem check_10010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010000) (cross:=mixed_10010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010000) (ps:=profiles) box_10010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt28 pt13 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw58,pw143,pw144] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10010001 : RayRectangle := box_1001000.half true true

private def pw145 := cornerPower qLo qHi (778047/16777216:ℚ) (76933098260,76933098266) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (7069503/16777216:ℚ) (2541642238949,2541642238976) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (18096321/16777216:ℚ) (11274527340642,11274527340654) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7610561/16777216:ℚ) (2856783063735,2856783063762) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (215279/2097152:ℚ) (271057426071,271057426081) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (477423/2097152:ℚ) (957860988862,957860988880) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (2144017/2097152:ℚ) (10356499065977,10356499065983) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1357585/2097152:ℚ) (5019488000677,5019488000703) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw149,pw150,pw151,pw152]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw71.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10010001 : Fin 3 → ℚ := ![(3996925/4194304:ℚ), (2021495/2097152:ℚ), (-1223083/1048576:ℚ)]

private def mixed_10010001 : ℚ := (-54283/16384:ℚ)

private def form_10010001 : CornerBilinear := cornerBilinearOf 0 shift_10010001 mixed_10010001

private theorem check_10010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010001) (cross:=mixed_10010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010001) (ps:=profiles) box_10010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw115,pw153,pw19] (by decide +kernel) (gx:=gap2Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_split box_1001000 true check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw154 := cornerPower qLo qHi (5193445/33554432:ℚ) (519653471515,519653471529) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (36749595/33554432:ℚ) (11550751583739,11550751583753) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (19972379/33554432:ℚ) (4394162385242,4394162385269) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw154,pw154,pw155,pw156]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001001 : Fin 3 → ℚ := ![(6830937/8388608:ℚ), (2774445/4194304:ℚ), (-30085/524288:ℚ)]

private def mixed_1001001 : ℚ := (-468511/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 0 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt25 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw133,pw20,pw116] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half true false

private def pw157 := cornerPower qLo qHi (328529/8388608:ℚ) (58853677757,58853677762) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2163537/8388608:ℚ) (1167371362700,1167371362720) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (8322223/8388608:ℚ) (9874861323764,9874861323768) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (5962927/8388608:ℚ) (5821841296527,5821841296551) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw142,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (986791/16777216:ℚ) (112127468625,112127468631) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2559655/16777216:ℚ) (507945545983,507945545997) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16314713/16777216:ℚ) (9566604721809,9566604721815) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (13693273/16777216:ℚ) (7247467734166,7247467734184) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw31,pw142,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap15Cap : ℚ := 4*(pw165.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw165 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010000 : Fin 3 → ℚ := ![(3566999/4194304:ℚ), (1206707/2097152:ℚ), (100115/131072:ℚ)]

private def mixed_1001010000 : ℚ := (230979/65536:ℚ)

private def form_1001010000 : CornerBilinear := cornerBilinearOf 0 shift_1001010000 mixed_1001010000

private theorem check_1001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010000) (cross:=mixed_1001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010000) (ps:=profiles) box_1001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt33 pt17 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw92,pw48,pw100] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1001010001 : RayRectangle := box_100101000.half true true

private def pw166 := cornerPower qLo qHi (2437725/33554432:ℚ) (156711147971,156711147978) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (4534877/33554432:ℚ) (419155676771,419155676783) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (33213859/33554432:ℚ) (9839606668311,9839606668315) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (26922403/33554432:ℚ) (7053755699928,7053755699948) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw170.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010001 : Fin 3 → ℚ := ![(14345237/16777216:ℚ), (293653/524288:ℚ), (323219/524288:ℚ)]

private def mixed_1001010001 : ℚ := (131537/32768:ℚ)

private def form_1001010001 : CornerBilinear := cornerBilinearOf 0 shift_1001010001 mixed_1001010001

private theorem check_1001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010001) (cross:=mixed_1001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010001) (ps:=profiles) box_1001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt29 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw92,pw57,pw100] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101000 :=
  adaptiveCornerCheck_split box_100101000 true check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw171 := cornerPower qLo qHi (4092135/33554432:ℚ) (356173302930,356173302941) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (33656601/33554432:ℚ) (10048303063625,10048303063628) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (25267993/33554432:ℚ) (6379192039668,6379192039690) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw171,pw171,pw172,pw173]⟩

private def shift_100101001 : Fin 3 → ℚ := ![(3962197/4194304:ℚ), (1952039/2097152:ℚ), (-857113/1048576:ℚ)]

private def mixed_100101001 : ℚ := (-251279/131072:ℚ)

private def form_100101001 : CornerBilinear := cornerBilinearOf 0 shift_100101001 mixed_100101001

private theorem check_100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101001) (cross:=mixed_100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101001) (ps:=profiles) box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw32,pw57,pw63] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw174 := cornerPower qLo qHi (137393/2097152:ℚ) (133025494576,133025494583) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (268465/2097152:ℚ) (384624580373,384624580385) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1959759/2097152:ℚ) (8981707878383,8981707878393) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1828687/2097152:ℚ) (8048403450320,8048403450335) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw44,pw7,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (1303925/16777216:ℚ) (174395775011,174395775019) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1828213/16777216:ℚ) (297966563233,297966563243) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (15997579/16777216:ℚ) (9273544227194,9273544227202) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (14424715/16777216:ℚ) (7870573930377,7870573930393) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw44,pw142,![pw178,pw179,pw180,pw181]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw71.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101000 : Fin 3 → ℚ := ![(13999415/16777216:ℚ), (469063/1048576:ℚ), (59971/524288:ℚ)]

private def mixed_10010101000 : ℚ := (-54755/32768:ℚ)

private def form_10010101000 : CornerBilinear := cornerBilinearOf 0 shift_10010101000 mixed_10010101000

private theorem check_10010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101000) (cross:=mixed_10010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101000) (ps:=profiles) box_10010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt34 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw132,pw48,pw81] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw182 := cornerPower qLo qHi (762079/8388608:ℚ) (223336940090,223336940098) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (8150817/8388608:ℚ) (9554452097581,9554452097587) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (7102241/8388608:ℚ) (7680967652940,7680967652956) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw44,pw44,![pw182,pw182,pw183,pw184]⟩

private def shift_10010101001 : Fin 3 → ℚ := ![(13951887/16777216:ℚ), (390631/1048576:ℚ), (107499/524288:ℚ)]

private def mixed_10010101001 : ℚ := (23677/32768:ℚ)

private def form_10010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101001 mixed_10010101001

private theorem check_10010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101001) (cross:=mixed_10010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101001) (ps:=profiles) box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw46,pw48,pw81] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def pw185 := cornerPower qLo qHi (1935875/16777216:ℚ) (326253118712,326253118722) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (887299/16777216:ℚ) (94745321933,94745321939) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (15889917/16777216:ℚ) (9174821663284,9174821663293) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (14841341/16777216:ℚ) (8233905805413,8233905805427) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw7,pw44,![pw185,pw186,pw187,pw188]⟩

private def gap18Cap : ℚ := 4*(pw142.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw142 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101 : Fin 3 → ℚ := ![(13807833/16777216:ℚ), (277481/1048576:ℚ), (146209/1048576:ℚ)]

private def mixed_1001010101 : ℚ := (-52339/65536:ℚ)

private def form_1001010101 : CornerBilinear := cornerBilinearOf 0 shift_1001010101 mixed_1001010101

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101) (cross:=mixed_1001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101) (ps:=profiles) box_1001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt18 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw48,pw110] (by decide +kernel) (gx:=gap18Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw189 := cornerPower qLo qHi (2279357/16777216:ℚ) (422653091314,422653091326) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1230781/16777216:ℚ) (159146851387,159146851395) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (16595011/16777216:ℚ) (9828416469366,9828416469370) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (13449283/16777216:ℚ) (7043859585981,7043859586000) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw44,pw31,![pw189,pw190,pw191,pw192]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(14484695/16777216:ℚ), (293973/1048576:ℚ), (-158905/524288:ℚ)]

private def mixed_1001010110 : ℚ := (36003/16384:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw46,pw57,pw81] (by decide +kernel) (gx:=gap17Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def box_100101011100 : RayRectangle := box_10010101110.half true false

private def pw193 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3521253/33554432:ℚ) (280697306406,280697306416) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2472677/33554432:ℚ) (160287333708,160287333716) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (33178907/33554432:ℚ) (9823200176982,9823200176986) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (27936027/33554432:ℚ) (7479289838785,7479289838803) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw44,pw193,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (3440995/33554432:ℚ) (270624877395,270624877405) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2392419/33554432:ℚ) (152120050203,152120050210) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (32210589/33554432:ℚ) (9372705551681,9372705551688) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (29064861/33554432:ℚ) (7963930068968,7963930068983) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw142,pw44,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (493813/4194304:ℚ) (336833659828,336833659839) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (231669/4194304:ℚ) (101495520962,101495520968) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (4093707/4194304:ℚ) (9622535104066,9622535104071) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3569419/4194304:ℚ) (7743793533616,7743793533632) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw142,pw193,![pw202,pw203,pw204,pw205]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw170.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw71.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011100 : Fin 3 → ℚ := ![(1754463/2097152:ℚ), (204753/524288:ℚ), (-21793/524288:ℚ)]

private def mixed_100101011100 : ℚ := (-9143/4096:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 0 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw91,pw48,pw81] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half true true

private def pw206 := cornerPower qLo qHi (2284157/16777216:ℚ) (424064651044,424064651056) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (711293/16777216:ℚ) (66737105502,66737105507) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (16590211/16777216:ℚ) (9823911109441,9823911109445) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (13968771/16777216:ℚ) (7479932725179,7479932725197) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw142,pw31,![pw206,pw207,pw208,pw209]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw91.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011101 : Fin 3 → ℚ := ![(6495969/8388608:ℚ), (-290979/131072:ℚ), (326129/524288:ℚ)]

private def mixed_100101011101 : ℚ := (419651/16384:ℚ)

private def form_100101011101 : CornerBilinear := cornerBilinearOf 0 shift_100101011101 mixed_100101011101

private theorem check_100101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011101) (cross:=mixed_100101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011101) (ps:=profiles) box_100101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt41 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw91,pw48,pw81] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_10010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 true check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw210 := cornerPower qLo qHi (4424425/33554432:ℚ) (403090446107,403090446119) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1278697/33554432:ℚ) (56359398827,56359398832) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (32275735/33554432:ℚ) (9402768378176,9402768378183) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (29130007/33554432:ℚ) (7992240759469,7992240759484) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw7,pw193,![pw210,pw211,pw212,pw213]⟩

private def gap22Cap : ℚ := 4*(pw165.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw165 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011110 : Fin 3 → ℚ := ![(218919/262144:ℚ), (179865/524288:ℚ), (-28387/524288:ℚ)]

private def mixed_100101011110 : ℚ := (-21583/8192:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 0 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt40 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw91,pw48,pw35] (by decide +kernel) (gx:=gap22Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw214 := cornerPower qLo qHi (4181251/33554432:ℚ) (368545172282,368545172293) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1559811/33554432:ℚ) (77224567117,77224567122) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (32518909/33554432:ℚ) (9515298996890,9515298996896) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (28848893/33554432:ℚ) (7870341731520,7870341731536) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw165,pw193,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (4754959/33554432:ℚ) (451851662636,451851662649) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1084943/33554432:ℚ) (43437245774,43437245779) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (32993777/33554432:ℚ) (9736468683041,9736468683045) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (28275185/33554432:ℚ) (7623718572300,7623718572317) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw165,pw31,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw223 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw223.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(3488509/4194304:ℚ), (-100909/262144:ℚ), (-2659/262144:ℚ)]

private def mixed_1001010111110 : ℚ := (22051/4096:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 0 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw71,pw48,pw81] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private def pw224 := cornerPower qLo qHi (2512727/16777216:ℚ) (493264881529,493264881542) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (415575/16777216:ℚ) (28473346414,28473346418) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (16361641/16777216:ℚ) (9610255752401,9610255752407) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (14264489/16777216:ℚ) (7732460559678,7732460559695) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw7,pw31,![pw224,pw225,pw226,pw227]⟩

private def gap24Cap : ℚ := 4*(pw222.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw222 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111111 : Fin 3 → ℚ := ![(7077939/8388608:ℚ), (100933/262144:ℚ), (-76741/524288:ℚ)]

private def mixed_1001010111111 : ℚ := (-27321/8192:ℚ)

private def form_1001010111111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111111 mixed_1001010111111

private theorem check_1001010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111111) (cross:=mixed_1001010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111111) (ps:=profiles) box_1001010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw71,pw48,pw81] (by decide +kernel) (gx:=gap24Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_100101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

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

private def pw228 := cornerPower qLo qHi (3387573/16777216:ℚ) (791987908356,791987908372) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1290421/16777216:ℚ) (171541831517,171541831524) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (17583947/16777216:ℚ) (10772776265934,10772776265942) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (11292491/16777216:ℚ) (5339457952733,5339457952759) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw31,pw15,![pw228,pw229,pw230,pw231]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(15654451/16777216:ℚ), (2383511/2097152:ℚ), (-1519889/2097152:ℚ)]

private def mixed_10010110 : ℚ := (-467015/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt36 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw32,pw47,pw72] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def pw232 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (1425555/8388608:ℚ) (602621991182,602621991197) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (901267/8388608:ℚ) (291360442527,291360442537) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (8535917/8388608:ℚ) (10279755031149,10279755031154) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (5914477/8388608:ℚ) (5747045160918,5747045160943) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw31,pw232,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (6254245/33554432:ℚ) (697671497924,697671497940) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2059941/33554432:ℚ) (120002887445,120002887451) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (33591643/33554432:ℚ) (10017582525744,10017582525748) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (25203035/33554432:ℚ) (6353219179354,6353219179376) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw44,pw232,![pw237,pw238,pw239,pw240]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(15313877/16777216:ℚ), (752889/1048576:ℚ), (-732401/1048576:ℚ)]

private def mixed_1001011100 : ℚ := (-42723/32768:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 0 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt51 pt41 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw45,pw57,pw63] (by decide +kernel) (gx:=gap17Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half true true

private def pw241 := cornerPower qLo qHi (3866337/16777216:ℚ) (976591412539,976591412557) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (720609/16777216:ℚ) (68127777759,68127777764) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (17105183/16777216:ℚ) (10311600847696,10311600847701) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (11862303/16777216:ℚ) (5772746627106,5772746627131) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw44,pw15,![pw241,pw242,pw243,pw244]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw132.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011101 : Fin 3 → ℚ := ![(7811371/8388608:ℚ), (428265/262144:ℚ), (-208839/262144:ℚ)]

private def mixed_1001011101 : ℚ := (-405503/65536:ℚ)

private def form_1001011101 : CornerBilinear := cornerBilinearOf 0 shift_1001011101 mixed_1001011101

private theorem check_1001011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011101) (cross:=mixed_1001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011101) (ps:=profiles) box_1001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw45,pw143,pw72] (by decide +kernel) (gx:=gap17Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_100101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half false false

private def box_10010111100 : RayRectangle := box_1001011110.half true false

private def pw245 := cornerPower qLo qHi (6338319/33554432:ℚ) (712594556028,712594556044) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (1095439/33554432:ℚ) (44105164551,44105164556) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (33507569/33554432:ℚ) (9977873041930,9977873041933) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (26167537/33554432:ℚ) (6742866846549,6742866846570) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw142,pw232,![pw245,pw246,pw247,pw248]⟩

private def shift_10010111100 : Fin 3 → ℚ := ![(3972065/4194304:ℚ), (165909/131072:ℚ), (-795903/1048576:ℚ)]

private def mixed_10010111100 : ℚ := (-37237/16384:ℚ)

private def form_10010111100 : CornerBilinear := cornerBilinearOf 0 shift_10010111100 mixed_10010111100

private theorem check_10010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111100) (cross:=mixed_10010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111100) (ps:=profiles) box_10010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt52 pt45 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw91,pw57,pw100] (by decide +kernel) (gx:=gap19Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_10010111101 : RayRectangle := box_1001011110.half true true

private def pw249 := cornerPower qLo qHi (8274989/33554432:ℚ) (1087353081460,1087353081479) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (934957/33554432:ℚ) (34312272086,34312272090) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (33668051/33554432:ℚ) (10053721701875,10053721701878) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (24230867/33554432:ℚ) (5969205291574,5969205291597) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw142,pw15,![pw249,pw250,pw251,pw252]⟩

private def shift_10010111101 : Fin 3 → ℚ := ![(4384889/4194304:ℚ), (1814937/524288:ℚ), (-1346335/1048576:ℚ)]

private def mixed_10010111101 : ℚ := (-458241/32768:ℚ)

private def form_10010111101 : CornerBilinear := cornerBilinearOf 0 shift_10010111101 mixed_10010111101

private theorem check_10010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111101) (cross:=mixed_10010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111101) (ps:=profiles) box_10010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw71,pw57,pw72] (by decide +kernel) (gx:=gap19Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1001011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 true check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half false true

private def box_10010111110 : RayRectangle := box_1001011111.half true false

private def box_100101111100 : RayRectangle := box_10010111110.half false false

private def pw253 := cornerPower qLo qHi (6595025/33554432:ℚ) (758876288907,758876288924) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (827857/33554432:ℚ) (28294752772,28294752776) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (33250863/33554432:ℚ) (9856987379275,9856987379279) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (26435119/33554432:ℚ) (6852477498708,6852477498728) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw165,pw232,![pw253,pw254,pw255,pw256]⟩

private def shift_100101111100 : Fin 3 → ℚ := ![(7827933/8388608:ℚ), (215621/262144:ℚ), (-861551/1048576:ℚ)]

private def mixed_100101111100 : ℚ := (-70061/16384:ℚ)

private def form_100101111100 : CornerBilinear := cornerBilinearOf 0 shift_100101111100 mixed_100101111100

private theorem check_100101111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111100) (cross:=mixed_100101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111100) (ps:=profiles) box_100101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt54 pt48 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw71,pw48,pw100] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_100101111101 : RayRectangle := box_10010111110.half false true

private def box_1001011111010 : RayRectangle := box_100101111101.half true false

private def pw257 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (5630775/33554432:ℚ) (590698741963,590698741978) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (912183/33554432:ℚ) (32997046009,32997046014) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (33166537/33554432:ℚ) (9817396112248,9817396112252) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (27399369/33554432:ℚ) (7252846927197,7252846927215) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw165,pw257,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (2843317/16777216:ℚ) (600013392891,600013392905) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (221877/16777216:ℚ) (10531188425,10531188428) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (16555339/16777216:ℚ) (9791202566006,9791202566011) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (13933899/16777216:ℚ) (7450358184207,7450358184224) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw7,pw257,![pw262,pw263,pw264,pw265]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011111010 : Fin 3 → ℚ := ![(7198241/8388608:ℚ), (-866895/262144:ℚ), (-34223/131072:ℚ)]

private def mixed_1001011111010 : ℚ := (53659/2048:ℚ)

private def form_1001011111010 : CornerBilinear := cornerBilinearOf 0 shift_1001011111010 mixed_1001011111010

private theorem check_1001011111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011111010) (cross:=mixed_1001011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011111010) (ps:=profiles) box_1001011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt57 pt49 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw71,pw48,pw81] (by decide +kernel) (gx:=gap24Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1001011111011 : RayRectangle := box_100101111101.half true true

private def pw266 := cornerPower qLo qHi (1675209/8388608:ℚ) (778264291487,778264291504) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (102345/8388608:ℚ) (9267847449,9267847452) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (8286263/8388608:ℚ) (9807318254216,9807318254220) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (6713399/8388608:ℚ) (7025203910496,7025203910516) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw232,![pw266,pw267,pw268,pw269]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011111011 : Fin 3 → ℚ := ![(2020199/2097152:ℚ), (456045/262144:ℚ), (-244957/262144:ℚ)]

private def mixed_1001011111011 : ℚ := (-1561/256:ℚ)

private def form_1001011111011 : CornerBilinear := cornerBilinearOf 0 shift_1001011111011 mixed_1001011111011

private theorem check_1001011111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011111011) (cross:=mixed_1001011111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011111011) (ps:=profiles) box_1001011111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw170,pw48,pw100] (by decide +kernel) (gx:=gap24Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_100101111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111101 :=
  adaptiveCornerCheck_split box_100101111101 true check_1001011111010 check_1001011111011

private theorem check_10010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111110 :=
  adaptiveCornerCheck_split box_10010111110 false check_100101111100 check_100101111101

private def box_10010111111 : RayRectangle := box_1001011111.half true true

private def box_100101111110 : RayRectangle := box_10010111111.half false false

private def pw270 := cornerPower qLo qHi (8376275/33554432:ℚ) (1108523086004,1108523086023) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (511955/33554432:ℚ) (13209516609,13209516612) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (33566765/33554432:ℚ) (10005826188263,10005826188266) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (24653869/33554432:ℚ) (6135208123272,6135208123295) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw165,pw15,![pw270,pw271,pw272,pw273]⟩

private def shift_100101111110 : Fin 3 → ℚ := ![(14802975/16777216:ℚ), (-230411/131072:ℚ), (-288627/524288:ℚ)]

private def mixed_100101111110 : ℚ := (38855/4096:ℚ)

private def form_100101111110 : CornerBilinear := cornerBilinearOf 0 shift_100101111110 mixed_100101111110

private theorem check_100101111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111110) (cross:=mixed_100101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111110) (ps:=profiles) box_100101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw71,pw57,pw63] (by decide +kernel) (gx:=gap23Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_100101111111 : RayRectangle := box_10010111111.half false true

private def pw274 := cornerPower qLo qHi (8464749/33554432:ℚ) (1127138218337,1127138218356) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (76141/33554432:ℚ) (644393302,644393305) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (33478291/33554432:ℚ) (9964058247264,9964058247267) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (25089683/33554432:ℚ) (6307990162323,6307990162345) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw274,pw275,pw276,pw277]⟩

private def shift_100101111111 : Fin 3 → ℚ := ![(15368119/16777216:ℚ), (52161/131072:ℚ), (-715337/1048576:ℚ)]

private def mixed_100101111111 : ℚ := (17337/16384:ℚ)

private def form_100101111111 : CornerBilinear := cornerBilinearOf 0 shift_100101111111 mixed_100101111111

private theorem check_100101111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111111) (cross:=mixed_100101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111111) (ps:=profiles) box_100101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw170,pw57,pw63] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_10010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111111 :=
  adaptiveCornerCheck_split box_10010111111 false check_100101111110 check_100101111111

private theorem check_1001011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_split box_1001011111 true check_10010111110 check_10010111111

private theorem check_100101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 false check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw278 := cornerPower qLo qHi (2407611/8388608:ℚ) (1382885274103,1382885274125) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (310459/8388608:ℚ) (53806152508,53806152513) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (10175301/8388608:ℚ) (13580344239130,13580344239161) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (3883845/8388608:ℚ) (2950829683381,2950829683408) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw283 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(14807939/16777216:ℚ), (2981473/4194304:ℚ), (-1386745/4194304:ℚ)]

private def mixed_100110 : ℚ := (-572025/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 0 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt32 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw282,pw283,pw36] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw284 := cornerPower qLo qHi (12526899/33554432:ℚ) (2097898805837,2097898805862) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (56013/33554432:ℚ) (396121463,396121466) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (37804749/33554432:ℚ) (12080793431926,12080793431944) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (16833229/33554432:ℚ) (3350989253462,3350989253489) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw289 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_1001110 : Fin 3 → ℚ := ![(3871719/4194304:ℚ), (1830205/2097152:ℚ), (-2872203/4194304:ℚ)]

private def mixed_1001110 : ℚ := (-657377/262144:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 0 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt62 pt50 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw46,pw288,pw289] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw290 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (4621285/16777216:ℚ) (1295653659746,1295653659767) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (426981/16777216:ℚ) (29721881766,29721881770) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (18447387/16777216:ℚ) (11623158777946,11623158777961) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (10058779/16777216:ℚ) (4444895382404,4444895382432) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw31,pw290,![pw291,pw292,pw293,pw294]⟩

private def pw295 := cornerPower qLo qHi (2648137/8388608:ℚ) (1608166081649,1608166081672) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (26697/8388608:ℚ) (1101509262,1101509265) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (8886199/8388608:ℚ) (10956339589165,10956339589175) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (5216183/8388608:ℚ) (4709377063708,4709377063735) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw44,pw290,![pw295,pw296,pw297,pw298]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw32.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111100 : Fin 3 → ℚ := ![(7295831/8388608:ℚ), (218987/262144:ℚ), (-288793/524288:ℚ)]

private def mixed_100111100 : ℚ := (-196225/65536:ℚ)

private def form_100111100 : CornerBilinear := cornerBilinearOf 0 shift_100111100 mixed_100111100

private theorem check_100111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111100) (cross:=mixed_100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111100) (ps:=profiles) box_100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt64 pt53 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw282,pw91,pw47,pw19] (by decide +kernel) (gx:=gap17Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half false false

private def pw299 := cornerPower qLo qHi (11496233/33554432:ℚ) (1830983474309,1830983474332) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (38103/33554432:ℚ) (215088471,215088474) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (34641111/33554432:ℚ) (10518139464068,10518139464075) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (21009623/33554432:ℚ) (4761315802871,4761315802898) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw142,pw290,![pw299,pw300,pw301,pw302]⟩

private def shift_1001111010 : Fin 3 → ℚ := ![(3781285/4194304:ℚ), (704713/524288:ℚ), (-742731/1048576:ℚ)]

private def mixed_1001111010 : ℚ := (-180685/32768:ℚ)

private def form_1001111010 : CornerBilinear := cornerBilinearOf 0 shift_1001111010 mixed_1001111010

private theorem check_1001111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111010) (cross:=mixed_1001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111010) (ps:=profiles) box_1001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt65 pt55 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw282,pw71,pw143,pw144] (by decide +kernel) (gx:=gap19Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001111011 : RayRectangle := box_100111101.half false true

private def pw303 := cornerPower qLo qHi (6138257/16777216:ℚ) (2031827211340,2031827211364) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (153199/16777216:ℚ) (5854989129,5854989132) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (16930415/16777216:ℚ) (10145114870105,10145114870109) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (10638959/16777216:ℚ) (4858044765772,4858044765798) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw7,pw290,![pw303,pw304,pw305,pw306]⟩

private def shift_1001111011 : Fin 3 → ℚ := ![(15935997/16777216:ℚ), (757785/262144:ℚ), (-1714613/2097152:ℚ)]

private def mixed_1001111011 : ℚ := (-590521/65536:ℚ)

private def form_1001111011 : CornerBilinear := cornerBilinearOf 0 shift_1001111011 mixed_1001111011

private theorem check_1001111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111011) (cross:=mixed_1001111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111011) (ps:=profiles) box_1001111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt66 pt61 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw170,pw143,pw144] (by decide +kernel) (gx:=gap22Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_100111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111101 :=
  adaptiveCornerCheck_split box_100111101 false check_1001111010 check_1001111011

private theorem check_10011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw307 := cornerPower qLo qHi (15177617/33554432:ℚ) (2843852263352,2843852263379) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1599599/33554432:ℚ) (80369935082,80369935088) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (35154031/33554432:ℚ) (10766046384454,10766046384462) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (18376815/33554432:ℚ) (3850920586704,3850920586732) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw307,pw308,pw309,pw310]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw109.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw311 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10011111 : Fin 3 → ℚ := ![(13204011/16777216:ℚ), (-1043235/1048576:ℚ), (-803951/2097152:ℚ)]

private def mixed_10011111 : ℚ := (191613/131072:ℚ)

private def form_10011111 : CornerBilinear := cornerBilinearOf 0 shift_10011111 mixed_10011111

private theorem check_10011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011111) (cross:=mixed_10011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011111) (ps:=profiles) box_10011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt63 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw71,pw311,pw116] (by decide +kernel) (gx:=gap4Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw312 := cornerPower qLo qHi (7793157/33554432:ℚ) (988726051311,988726051330) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (59315707/33554432:ℚ) (24668976772787,24668976772940) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw312,pw312,pw313,pw312]⟩

private def pw314 := cornerPower qLo qHi (8294311/16777216:ℚ) (3274139938517,3274139938544) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (94297/16777216:ℚ) (2713204196,2713204200) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (25260121/16777216:ℚ) (19128127231307,19128127231394) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw314,pw315,pw316,pw315]⟩

private def pw317 := cornerPower (2-qHi) (2-qLo) (32/57:ℚ) (7869366531100,7869366531151) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(21285819/16777216:ℚ), (8567615/8388608:ℚ), (-6557737/8388608:ℚ)]

private def mixed_1010 : ℚ := (-1121809/1048576:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 0 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt69 pt27 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw49,pw317,pw282] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def pw318 := cornerPower qLo qHi (25202205/33554432:ℚ) (6352887564560,6352887564582) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (8352227/33554432:ℚ) (1103483129449,1103483129469) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (41906659/33554432:ℚ) (14223334291461,14223334291498) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw318,pw319,pw320,pw319]⟩

private def pw321 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(11624187/16777216:ℚ), (-1094017/8388608:ℚ), (-408995/2097152:ℚ)]

private def mixed_1011 : ℚ := (434521/4194304:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 0 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt70 pt68 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw32,pw321,pw49] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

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

private def pw322 := cornerPower qLo qHi (5214649/33554432:ℚ) (523020238782,523020238796) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1020345/33554432:ℚ) (39410084653,39410084658) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (28339783/33554432:ℚ) (7651342757382,7651342757399) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (32534087/33554432:ℚ) (9522339104414,9522339104420) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw31,pw7,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (1574239/8388608:ℚ) (705238094798,705238094814) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (1375/8388608:ℚ) (10006983,10006986) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (7338657/8388608:ℚ) (8090138945935,8090138945949) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (7862945/8388608:ℚ) (9025165279824,9025165279833) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw326,pw327,pw328,pw329]⟩

private def gap31Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000 : Fin 3 → ℚ := ![(13807833/16777216:ℚ), (-74057/1048576:ℚ), (146209/1048576:ℚ)]

private def mixed_110000000 : ℚ := (-44985/32768:ℚ)

private def form_110000000 : CornerBilinear := cornerBilinearOf 0 shift_110000000 mixed_110000000

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000) (cross:=mixed_110000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000) (ps:=profiles) box_110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt40 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw91,pw93,pw48] (by decide +kernel) (gx:=gap31Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw330 := cornerPower qLo qHi (7961393/33554432:ℚ) (1022768901110,1022768901129) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (427215/33554432:ℚ) (9915900904,9915900908) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (29787343/33554432:ℚ) (8279969000666,8279969000679) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw330,pw331,pw332,pw332]⟩

private def shift_110000001 : Fin 3 → ℚ := ![(7029585/8388608:ℚ), (182679/2097152:ℚ), (-13141/131072:ℚ)]

private def mixed_110000001 : ℚ := (-510733/131072:ℚ)

private def form_110000001 : CornerBilinear := cornerBilinearOf 0 shift_110000001 mixed_110000001

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001) (cross:=mixed_110000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001) (ps:=profiles) box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt49 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw71,pw48,pw110] (by decide +kernel) (gx:=gap31Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw333 := cornerPower qLo qHi (1999149/8388608:ℚ) (1029945985826,1029945985844) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (98003/8388608:ℚ) (8652435595,8652435599) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (6389459/8388608:ℚ) (6495558829049,6495558829071) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (8486611/8388608:ℚ) (10185800784819,10185800784823) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (10243069/33554432:ℚ) (1524886261518,1524886261541) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (2339843/33554432:ℚ) (146855677073,146855677080) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (27505667/33554432:ℚ) (7297495161413,7297495161431) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (31699971/33554432:ℚ) (9138304992156,9138304992164) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw337,pw338,pw339,pw340]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(7172257/8388608:ℚ), (-684795/2097152:ℚ), (-1149863/2097152:ℚ)]

private def mixed_11000001 : ℚ := (500271/262144:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw91,pw35,pw57] (by decide +kernel) (gx:=gap14Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw341 := cornerPower qLo qHi (6350207/33554432:ℚ) (714714060364,714714060380) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (58751/33554432:ℚ) (427246967,427246970) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (31398529/33554432:ℚ) (9000958248742,9000958248751) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (29301377/33554432:ℚ) (8066890409783,8066890409798) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw44,pw31,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (8086925/33554432:ℚ) (1048446582687,1048446582706) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (301683/33554432:ℚ) (5712829085,5712829088) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (31758963/33554432:ℚ) (9165273390447,9165273390455) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (27564659/33554432:ℚ) (7322317117872,7322317117890) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw44,pw232,![pw345,pw346,pw347,pw348]⟩

private def shift_1100001000 : Fin 3 → ℚ := ![(7551263/8388608:ℚ), (-153505/1048576:ℚ), (-313403/524288:ℚ)]

private def mixed_1100001000 : ℚ := (-7667/8192:ℚ)

private def form_1100001000 : CornerBilinear := cornerBilinearOf 0 shift_1100001000 mixed_1100001000

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000) (cross:=mixed_1100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000) (ps:=profiles) box_1100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt59 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw170,pw48,pw81] (by decide +kernel) (gx:=gap12Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def box_11000010010 : RayRectangle := box_1100001001.half false false

private def pw349 := cornerPower qLo qHi (3656025/16777216:ℚ) (893744314599,893744314617) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (13991/16777216:ℚ) (131857457,131857460) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (16266919/16777216:ℚ) (9522223593668,9522223593674) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (13645479/16777216:ℚ) (7207415421128,7207415421147) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw142,pw232,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower qLo qHi (1111405/4194304:ℚ) (1218465814761,1218465814781) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (68243/4194304:ℚ) (14626257917,14626257920) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (4131475/4194304:ℚ) (9763621311636,9763621311641) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (3213971/4194304:ℚ) (6557674915016,6557674915038) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw142,pw15,![pw353,pw354,pw355,pw356]⟩

private def shift_11000010010 : Fin 3 → ℚ := ![(15368119/16777216:ℚ), (-641095/524288:ℚ), (-715337/1048576:ℚ)]

private def mixed_11000010010 : ℚ := (184723/32768:ℚ)

private def form_11000010010 : CornerBilinear := cornerBilinearOf 0 shift_11000010010 mixed_11000010010

private theorem check_11000010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010010) (cross:=mixed_11000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010010) (ps:=profiles) box_11000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw170,pw48,pw100] (by decide +kernel) (gx:=gap15Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11000010011 : RayRectangle := box_1100001001.half false true

private def pw357 := cornerPower qLo qHi (4757557/16777216:ℚ) (1356729068461,1356729068482) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (485323/16777216:ℚ) (36411250890,36411250894) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (16213963/16777216:ℚ) (9473138080423,9473138080430) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (13068235/16777216:ℚ) (6730183052296,6730183052317) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw44,pw15,![pw357,pw358,pw359,pw360]⟩

private def shift_11000010011 : Fin 3 → ℚ := ![(7715307/8388608:ℚ), (-351795/262144:ℚ), (-681615/1048576:ℚ)]

private def mixed_11000010011 : ℚ := (151001/32768:ℚ)

private def form_11000010011 : CornerBilinear := cornerBilinearOf 0 shift_11000010011 mixed_11000010011

private theorem check_11000010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010011) (cross:=mixed_11000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010011) (ps:=profiles) box_11000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw170,pw48,pw100] (by decide +kernel) (gx:=gap16Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_split box_1100001001 false check_11000010010 check_11000010011

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw361 := cornerPower qLo qHi (10640887/33554432:ℚ) (1619813402188,1619813402211) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (1942025/33554432:ℚ) (109299131468,109299131474) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (31302153/33554432:ℚ) (8957208344876,8957208344885) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (27107849/33554432:ℚ) (7130919978519,7130919978538) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw31,pw15,![pw361,pw362,pw363,pw364]⟩

private def shift_110000101 : Fin 3 → ℚ := ![(15688515/16777216:ℚ), (-1048023/1048576:ℚ), (-97073/131072:ℚ)]

private def mixed_110000101 : ℚ := (485413/131072:ℚ)

private def form_110000101 : CornerBilinear := cornerBilinearOf 0 shift_110000101 mixed_110000101

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101) (cross:=mixed_110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101) (ps:=profiles) box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt81 pt74 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw282,pw71,pw93,pw35] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw365 := cornerPower qLo qHi (12621993/33554432:ℚ) (2123196168424,2123196168450) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (4155223/33554432:ℚ) (364915627465,364915627476) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (29321047/33554432:ℚ) (8075475141597,8075475141612) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw365,pw366,pw367,pw367]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(14077563/16777216:ℚ), (-242547/1048576:ℚ), (-27591/65536:ℚ)]

private def mixed_11000011 : ℚ := (150285/131072:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt82 pt76 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw45,pw110,pw93] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw368 := cornerPower qLo qHi (16443897/33554432:ℚ) (3228981541110,3228981541137) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (8721927/33554432:ℚ) (1181895538448,1181895538468) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (25499143/33554432:ℚ) (6471931977911,6471931977933) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (33887751/33554432:ℚ) (10157901924586,10157901924590) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw368,pw369,pw370,pw371]⟩

private def shift_110001 : Fin 3 → ℚ := ![(1607345/2097152:ℚ), (29041/1048576:ℚ), (-687329/4194304:ℚ)]

private def mixed_110001 : ℚ := (64059/262144:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 0 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt83 pt22 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw92,pw81,pw311] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def box_1100100000 : RayRectangle := box_110010000.half false false

private def pw372 := cornerPower qLo qHi (12637175/33554432:ℚ) (2127245309415,2127245309440) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (994313/33554432:ℚ) (37828391107,37828391111) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (33500169/33554432:ℚ) (9974380692346,9974380692349) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (21965833/33554432:ℚ) (5109323374829,5109323374855) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw142,pw290,![pw372,pw373,pw374,pw375]⟩

private def shift_1100100000 : Fin 3 → ℚ := ![(15935997/16777216:ℚ), (-33863/524288:ℚ), (-1714613/2097152:ℚ)]

private def mixed_1100100000 : ℚ := (32915/32768:ℚ)

private def form_1100100000 : CornerBilinear := cornerBilinearOf 0 shift_1100100000 mixed_1100100000

private theorem check_1100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100000) (cross:=mixed_1100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100000) (ps:=profiles) box_1100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt67 pt80 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw170,pw57,pw72] (by decide +kernel) (gx:=gap15Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1100100001 : RayRectangle := box_110010000.half false true

private def pw376 := cornerPower qLo qHi (6430601/16777216:ℚ) (2187324969511,2187324969537) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (909431/16777216:ℚ) (98518206561,98518206567) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (16638071/16777216:ℚ) (9868867386611,9868867386615) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (11395191/16777216:ℚ) (5416628057484,5416628057509) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw44,pw290,![pw376,pw377,pw378,pw379]⟩

private def shift_1100100001 : Fin 3 → ℚ := ![(8400707/8388608:ℚ), (-56205/32768:ℚ), (-1024315/1048576:ℚ)]

private def mixed_1100100001 : ℚ := (399847/65536:ℚ)

private def form_1100100001 : CornerBilinear := cornerBilinearOf 0 shift_1100100001 mixed_1100100001

private theorem check_1100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100001) (cross:=mixed_1100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100001) (ps:=profiles) box_1100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt85 pt81 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw71,pw48,pw72] (by decide +kernel) (gx:=gap16Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_split box_110010000 false check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw380 := cornerPower qLo qHi (8126405/16777216:ℚ) (3169712218039,3169712218067) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (1310779/16777216:ℚ) (175850942994,175850943001) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (17039419/16777216:ℚ) (10248835970621,10248835970626) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (9699387/16777216:ℚ) (4195827112863,4195827112890) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw380,pw381,pw382,pw383]⟩

private def shift_110010001 : Fin 3 → ℚ := ![(13204011/16777216:ℚ), (1935403/1048576:ℚ), (-803951/2097152:ℚ)]

private def mixed_110010001 : ℚ := (-490505/131072:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 0 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt68 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw91,pw143,pw289] (by decide +kernel) (gx:=gap12Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def box_110010010 : RayRectangle := box_11001001.half true false

private def pw384 := cornerPower qLo qHi (13158589/33554432:ℚ) (2268028160205,2268028160231) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3618627/33554432:ℚ) (293099208026,293099208036) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (32978755/33554432:ℚ) (9729443488666,9729443488671) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (24590147/33554432:ℚ) (6110093651284,6110093651308) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw31,pw290,![pw384,pw385,pw386,pw387]⟩

private def shift_110010010 : Fin 3 → ℚ := ![(16736823/16777216:ℚ), (-1733969/1048576:ℚ), (-1038661/1048576:ℚ)]

private def mixed_110010010 : ℚ := (414193/65536:ℚ)

private def form_110010010 : CornerBilinear := cornerBilinearOf 0 shift_110010010 mixed_110010010

private theorem check_110010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010) (cross:=mixed_110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010) (ps:=profiles) box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt86 pt82 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw45,pw48,pw63] (by decide +kernel) (gx:=gap13Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_110010011 : RayRectangle := box_11001001.half true true

private def pw388 := cornerPower qLo qHi (4231559/8388608:ℚ) (3380382053347,3380382053374) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (1011321/8388608:ℚ) (349731755399,349731755410) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (8351353/8388608:ℚ) (9929701053371,9929701053375) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (5205625/8388608:ℚ) (4694277860134,4694277860161) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw388,pw389,pw390,pw391]⟩

private def shift_110010011 : Fin 3 → ℚ := ![(3315027/4194304:ℚ), (939653/524288:ℚ), (-918417/2097152:ℚ)]

private def mixed_110010011 : ℚ := (-376039/131072:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 0 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw45,pw57,pw144] (by decide +kernel) (gx:=gap13Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 true check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw392 := cornerPower qLo qHi (7462683/16777216:ℚ) (2769304578316,2769304578343) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (3023077/16777216:ℚ) (661239625139,661239625154) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (15605989/16777216:ℚ) (8916344673646,8916344673656) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (13508837/16777216:ℚ) (7093359362911,7093359362931) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw15,pw290,![pw392,pw393,pw394,pw395]⟩

private def shift_11001010 : Fin 3 → ℚ := ![(13581497/16777216:ℚ), (-78153/524288:ℚ), (-634879/2097152:ℚ)]

private def mixed_11001010 : ℚ := (214329/262144:ℚ)

private def form_11001010 : CornerBilinear := cornerBilinearOf 0 shift_11001010 mixed_11001010

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001010) (cross:=mixed_11001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001010) (ps:=profiles) box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt88 pt83 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw132,pw48,pw81] (by decide +kernel) (gx:=gap14Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def box_110010110 : RayRectangle := box_11001011.half false false

private def pw396 := cornerPower qLo qHi (7012419/16777216:ℚ) (2509191029323,2509191029350) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (2424765/16777216:ℚ) (466178101419,466178101432) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (16056253/16777216:ℚ) (9327510393356,9327510393364) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (12910525/16777216:ℚ) (6601905715492,6601905715514) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw232,pw290,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (17040375/33554432:ℚ) (3416582453197,3416582453225) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (6028297/33554432:ℚ) (658146968646,658146968661) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (33291273/33554432:ℚ) (9875980810977,9875980810981) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (22805513/33554432:ℚ) (5422329022164,5422329022189) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw232,pw3,![pw400,pw401,pw402,pw403]⟩

private def shift_110010110 : Fin 3 → ℚ := ![(10583363/8388608:ℚ), (-2074003/1048576:ℚ), (-3174715/2097152:ℚ)]

private def mixed_110010110 : ℚ := (376055/65536:ℚ)

private def form_110010110 : CornerBilinear := cornerBilinearOf 0 shift_110010110 mixed_110010110

private theorem check_110010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010110) (cross:=mixed_110010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010110) (ps:=profiles) box_110010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw132,pw48,pw72] (by decide +kernel) (gx:=gap25Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_110010111 : RayRectangle := box_11001011.half false true

private def pw404 := cornerPower qLo qHi (4362219/8388608:ℚ) (3547304658767,3547304658794) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (1929237/8388608:ℚ) (973445388872,973445388890) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (8220693/8388608:ℚ) (9684600241347,9684600241352) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (6123541/8388608:ℚ) (6072336111264,6072336111287) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw404,pw405,pw406,pw407]⟩

private def shift_110010111 : Fin 3 → ℚ := ![(1183051/1048576:ℚ), (-1328033/1048576:ℚ), (-1197233/1048576:ℚ)]

private def mixed_110010111 : ℚ := (492027/131072:ℚ)

private def form_110010111 : CornerBilinear := cornerBilinearOf 0 shift_110010111 mixed_110010111

private theorem check_110010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010111) (cross:=mixed_110010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010111) (ps:=profiles) box_110010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt90 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw32,pw48,pw63] (by decide +kernel) (gx:=gap26Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_split box_11001011 false check_110010110 check_110010111

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw408 := cornerPower qLo qHi (4562173/8388608:ℚ) (3808453443703,3808453443731) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (2777859/8388608:ℚ) (1734803023962,1734803023985) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (6972163/8388608:ℚ) (7459196670500,7459196670517) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (8020739/8388608:ℚ) (9313910011490,9313910011498) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw3,pw290,![pw408,pw409,pw410,pw411]⟩

private def shift_1100110 : Fin 3 → ℚ := ![(13581029/16777216:ℚ), (-156189/1048576:ℚ), (-704799/2097152:ℚ)]

private def mixed_1100110 : ℚ := (249289/262144:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt90 pt84 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw282,pw110,pw57] (by decide +kernel) (gx:=gap11Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw412 := cornerPower qLo qHi (20413603/33554432:ℚ) (4549013057441,4549013057468) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (13140829/33554432:ℚ) (2263178296143,2263178296168) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (29918045/33554432:ℚ) (8337626370959,8337626370972) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw412,pw413,pw414,pw414]⟩

private def shift_1100111 : Fin 3 → ℚ := ![(13821503/16777216:ℚ), (-204819/4194304:ℚ), (-784957/2097152:ℚ)]

private def mixed_1100111 : ℚ := (358599/524288:ℚ)

private def form_1100111 : CornerBilinear := cornerBilinearOf 0 shift_1100111 mixed_1100111

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100111) (cross:=mixed_1100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100111) (ps:=profiles) box_1100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt93 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw17,pw48,pw93] (by decide +kernel) (gx:=gap11Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw415 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw415,pw416,pw416,pw417]⟩

private def pw418 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(2692115/4194304:ℚ), (580657/2097152:ℚ), (-355097/4194304:ℚ)]

private def mixed_11010 : ℚ := (11265/131072:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt84 pt23 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw289,pw418,pw72,pw111] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw419 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw419,pw420,pw420,pw421]⟩

private def shift_11011 : Fin 3 → ℚ := ![(5002623/8388608:ℚ), (2686387/8388608:ℚ), (408117/4194304:ℚ)]

private def mixed_11011 : ℚ := (-183519/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw19,pw35,pw283] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def pw422 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (20341427/33554432:ℚ) (4523547114900,4523547114927) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (4824397/33554432:ℚ) (462354643951,462354643964) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (38378829/33554432:ℚ) (12372846059848,12372846059869) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (13213005/33554432:ℚ) (2282911808531,2282911808557) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw7,pw422,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (10632365/16777216:ℚ) (4853273302677,4853273302703) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (2999123/16777216:ℚ) (652954521841,652954521856) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (18727763/16777216:ℚ) (11904395108567,11904395108584) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (7193427/16777216:ℚ) (2612618898719,2612618898745) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw44,pw422,![pw427,pw428,pw429,pw430]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100000 : Fin 3 → ℚ := ![(11927219/16777216:ℚ), (-330397/1048576:ℚ), (-484753/2097152:ℚ)]

private def mixed_11100000 : ℚ := (75945/131072:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 0 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt98 pt87 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw132,pw311,pw418] (by decide +kernel) (gx:=gap12Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half false true

private def pw431 := cornerPower qLo qHi (11075507/16777216:ℚ) (5177761708274,5177761708300) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (3604557/16777216:ℚ) (873884964308,873884964325) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (18284621/16777216:ℚ) (11461034366213,11461034366226) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (7798861/16777216:ℚ) (2969619871807,2969619871834) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw31,pw422,![pw431,pw432,pw433,pw434]⟩

private def shift_11100001 : Fin 3 → ℚ := ![(2698989/4194304:ℚ), (400433/524288:ℚ), (-302379/2097152:ℚ)]

private def mixed_11100001 : ℚ := (-106429/131072:ℚ)

private def form_11100001 : CornerBilinear := cornerBilinearOf 0 shift_11100001 mixed_11100001

private theorem check_11100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100001) (cross:=mixed_11100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100001) (ps:=profiles) box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt99 pt89 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw289,pw33,pw47,pw36] (by decide +kernel) (gx:=gap13Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_1110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def box_111000100 : RayRectangle := box_11100010.half false false

private def pw435 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (19727019/33554432:ℚ) (4308910674804,4308910674831) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (5438805/33554432:ℚ) (559099474642,559099474656) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (34798933/33554432:ℚ) (10594191633009,10594191633016) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (18021717/33554432:ℚ) (3733648825919,3733648825947) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw31,pw435,![pw436,pw437,pw438,pw439]⟩

private def pw440 := cornerPower qLo qHi (20615071/33554432:ℚ) (4620375993075,4620375993102) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (6647905/33554432:ℚ) (768543053670,768543053686) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (33910881/33554432:ℚ) (10168893060409,10168893060413) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (19230817/33554432:ℚ) (4138394589045,4138394589072) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw232,pw435,![pw440,pw441,pw442,pw443]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000100 : Fin 3 → ℚ := ![(2545543/8388608:ℚ), (4030089/1048576:ℚ), (844195/2097152:ℚ)]

private def mixed_111000100 : ℚ := (-773913/131072:ℚ)

private def form_111000100 : CornerBilinear := cornerBilinearOf 0 shift_111000100 mixed_111000100

private theorem check_111000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000100) (cross:=mixed_111000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000100) (ps:=profiles) box_111000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt101 pt92 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw33,pw143,pw289] (by decide +kernel) (gx:=gap25Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_111000101 : RayRectangle := box_11100010.half false true

private def pw444 := cornerPower qLo qHi (21245855/33554432:ℚ) (4846447274906,4846447274932) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (8114273/33554432:ℚ) (1054071765015,1054071765034) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (33280097/33554432:ℚ) (9870726538705,9870726538709) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (20697185/33554432:ℚ) (4649579436936,4649579436963) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw15,pw435,![pw444,pw445,pw446,pw447]⟩

private def shift_111000101 : Fin 3 → ℚ := ![(3148433/4194304:ℚ), (1529207/1048576:ℚ), (-810695/2097152:ℚ)]

private def mixed_111000101 : ℚ := (-222283/131072:ℚ)

private def form_111000101 : CornerBilinear := cornerBilinearOf 0 shift_111000101 mixed_111000101

private theorem check_111000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000101) (cross:=mixed_111000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000101) (ps:=profiles) box_111000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt102 pt93 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw32,pw57,pw144] (by decide +kernel) (gx:=gap26Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100010 :=
  adaptiveCornerCheck_split box_11100010 false check_111000100 check_111000101

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw448 := cornerPower qLo qHi (23834487/33554432:ℚ) (5815180494788,5815180494813) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (9719945/33554432:ℚ) (1403310370045,1403310370066) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (34885769/33554432:ℚ) (10636122847530,10636122847537) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (18108553/33554432:ℚ) (3762202849533,3762202849561) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw15,pw422,![pw448,pw449,pw450,pw451]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw36.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100011 : Fin 3 → ℚ := ![(9865823/16777216:ℚ), (1401501/2097152:ℚ), (-81103/1048576:ℚ)]

private def mixed_11100011 : ℚ := (-164637/262144:ℚ)

private def form_11100011 : CornerBilinear := cornerBilinearOf 0 shift_11100011 mixed_11100011

private theorem check_11100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100011) (cross:=mixed_11100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100011) (ps:=profiles) box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt100 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw99,pw153,pw36] (by decide +kernel) (gx:=gap14Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_1110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw452 := cornerPower qLo qHi (26894903/33554432:ℚ) (7042339317911,7042339317931) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (10853833/33554432:ℚ) (1671491113039,1671491113062) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (40213961/33554432:ℚ) (13323575412819,13323575412847) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw31,pw0,![pw452,pw453,pw454,pw453]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw144.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010 : Fin 3 → ℚ := ![(11018123/16777216:ℚ), (-31551/1048576:ℚ), (-333237/2097152:ℚ)]

private def mixed_1110010 : ℚ := (116889/524288:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 0 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt71 pt100 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw282,pw125,pw115] (by decide +kernel) (gx:=gap31Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw455 := cornerPower qLo qHi (7125589/8388608:ℚ) (7721027233166,7721027233183) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (3360171/8388608:ℚ) (2345574296264,2345574296290) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (9651627/8388608:ℚ) (12489385288784,12489385288806) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw455,pw456,pw457,pw456]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(5384701/8388608:ℚ), (185619/2097152:ℚ), (-625605/4194304:ℚ)]

private def mixed_1110011 : ℚ := (19005/131072:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 0 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt105 pt104 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw17,pw288,pw49] (by decide +kernel) (gx:=gap14Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def box_11101000 : RayRectangle := box_1110100.half false false

private def box_111010000 : RayRectangle := box_11101000.half true false

private def pw458 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (4784047/8388608:ℚ) (4106165243553,4106165243580) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (2031697/8388608:ℚ) (1056649666031,1056649666050) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (8323153/8388608:ℚ) (9876610396181,9876610396184) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (5701713/8388608:ℚ) (5422833628904,5422833628929) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw458,![pw459,pw460,pw461,pw462]⟩

private def pw463 := cornerPower qLo qHi (4709145/8388608:ℚ) (4004737743576,4004737743604) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (2630887/8388608:ℚ) (1591594285892,1591594285915) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (7873767/8388608:ℚ) (9044860970013,9044860970022) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (6825191/8388608:ℚ) (7211520460156,7211520460175) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw290,pw3,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (2491561/4194304:ℚ) (4380260094397,4380260094424) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (1440599/4194304:ℚ) (1838197973408,1838197973432) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (4062039/4194304:ℚ) (9504821248486,9504821248492) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (3275607/4194304:ℚ) (6758114808770,6758114808791) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw290,pw458,![pw467,pw468,pw469,pw470]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010000 : Fin 3 → ℚ := ![(6266177/4194304:ℚ), (-502723/262144:ℚ), (-227693/131072:ℚ)]

private def mixed_111010000 : ℚ := (147851/32768:ℚ)

private def form_111010000 : CornerBilinear := cornerBilinearOf 0 shift_111010000 mixed_111010000

private theorem check_111010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010000) (cross:=mixed_111010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010000) (ps:=profiles) box_111010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw282,pw48,pw100] (by decide +kernel) (gx:=gap29Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_111010001 : RayRectangle := box_11101000.half true true

private def pw471 := cornerPower qLo qHi (10743741/16777216:ℚ) (4934097633802,4934097633829) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (6033475/16777216:ℚ) (1977129589034,1977129589059) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (16519235/16777216:ℚ) (9757380893125,9757380893130) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (12324931/16777216:ℚ) (6133627741894,6133627741917) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw290,pw435,![pw471,pw472,pw473,pw474]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw49.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010001 : Fin 3 → ℚ := ![(28204745/16777216:ℚ), (-3691205/2097152:ℚ), (-2170437/1048576:ℚ)]

private def mixed_111010001 : ℚ := (554673/131072:ℚ)

private def form_111010001 : CornerBilinear := cornerBilinearOf 0 shift_111010001 mixed_111010001

private theorem check_111010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010001) (cross:=mixed_111010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010001) (ps:=profiles) box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt103 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw109,pw48,pw72] (by decide +kernel) (gx:=gap29Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_11101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_split box_11101000 true check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half false true

private def pw475 := cornerPower qLo qHi (11289011/16777216:ℚ) (5336850199424,5336850199449) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (7585357/16777216:ℚ) (2841802505648,2841802505675) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (15973965/16777216:ℚ) (9251857577856,9251857577864) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (13876813/16777216:ℚ) (7402037609750,7402037609768) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw435,![pw475,pw476,pw477,pw478]⟩

private def shift_11101001 : Fin 3 → ℚ := ![(19113109/16777216:ℚ), (-1425803/2097152:ℚ), (-2013199/2097152:ℚ)]

private def mixed_11101001 : ℚ := (486483/262144:ℚ)

private def form_11101001 : CornerBilinear := cornerBilinearOf 0 shift_11101001 mixed_11101001

private theorem check_11101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001) (cross:=mixed_11101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001) (ps:=profiles) box_11101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt110 pt95 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw289,pw115,pw48,pw35] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 false check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def box_111010100 : RayRectangle := box_11101010.half true false

private def pw479 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (22655097/33554432:ℚ) (5365754658464,5365754658490) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (8802183/33554432:ℚ) (1199178927976,1199178927996) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (33968007/33554432:ℚ) (10196057534023,10196057534027) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (19287943/33554432:ℚ) (4157895907679,4157895907707) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw15,pw479,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (23351237/33554432:ℚ) (5629418085083,5629418085108) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (12300347/33554432:ℚ) (2038082622683,2038082622707) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (33271867/33554432:ℚ) (9866857955437,9866857955441) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (22786107/33554432:ℚ) (5415017750439,5415017750465) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw290,pw479,![pw484,pw485,pw486,pw487]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw36.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(1016775/16777216:ℚ), (6400655/2097152:ℚ), (68545/131072:ℚ)]

private def mixed_111010100 : ℚ := (-454513/131072:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt112 pt110 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw109,pw57,pw144] (by decide +kernel) (gx:=gap29Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half true true

private def pw488 := cornerPower qLo qHi (25423393/33554432:ℚ) (6441485832085,6441485832107) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (12325343/33554432:ℚ) (2044650906482,2044650906507) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (33296863/33554432:ℚ) (9878609274548,9878609274552) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (20713951/33554432:ℚ) (4655550528301,4655550528328) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw290,pw422,![pw488,pw489,pw490,pw491]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw289.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010101 : Fin 3 → ℚ := ![(-11153163/16777216:ℚ), (5610719/1048576:ℚ), (827359/524288:ℚ)]

private def mixed_111010101 : ℚ := (-446383/65536:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt104 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw109,pw143,pw289] (by decide +kernel) (gx:=gap29Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 true check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half false true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw492 := cornerPower qLo qHi (23905383/33554432:ℚ) (5842619958978,5842619959002) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (15940505/33554432:ℚ) (3073720216753,3073720216781) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (32717721/33554432:ℚ) (9607667370290,9607667370296) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (26426265/33554432:ℚ) (6848840172019,6848840172039) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw3,pw479,![pw492,pw493,pw494,pw495]⟩

private def shift_111010110 : Fin 3 → ℚ := ![(8322681/4194304:ℚ), (-272333/131072:ℚ), (-2424361/1048576:ℚ)]

private def mixed_111010110 : ℚ := (268197/65536:ℚ)

private def form_111010110 : CornerBilinear := cornerBilinearOf 0 shift_111010110 mixed_111010110

private theorem check_111010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010110) (cross:=mixed_111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010110) (ps:=profiles) box_111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt113 pt111 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw16,pw48,pw100] (by decide +kernel) (gx:=gap30Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def pw496 := cornerPower qLo qHi (6352847/8388608:ℚ) (6436665536036,6436665536058) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (4132913/8388608:ℚ) (3256336024934,3256336024962) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (8327217/8388608:ℚ) (9884254995877,9884254995881) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (6230065/8388608:ℚ) (6240610661120,6240610661143) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw3,pw422,![pw496,pw497,pw498,pw499]⟩

private def shift_111010111 : Fin 3 → ℚ := ![(9141279/4194304:ℚ), (-4684655/2097152:ℚ), (-2722033/1048576:ℚ)]

private def mixed_111010111 : ℚ := (566151/131072:ℚ)

private def form_111010111 : CornerBilinear := cornerBilinearOf 0 shift_111010111 mixed_111010111

private theorem check_111010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010111) (cross:=mixed_111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010111) (ps:=profiles) box_111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw16,pw48,pw63] (by decide +kernel) (gx:=gap30Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw500 := cornerPower qLo qHi (30040389/33554432:ℚ) (8391730413720,8391730413733) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (16096955/33554432:ℚ) (3121671477600,3121671477628) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (37068475/33554432:ℚ) (11710010383695,11710010383710) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw290,pw0,![pw500,pw501,pw502,pw501]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(5214693/8388608:ℚ), (355627/2097152:ℚ), (-575311/4194304:ℚ)]

private def mixed_1110110 : ℚ := (50873/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 0 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt106 pt114 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw16,pw311,pw36] (by decide +kernel) (gx:=gap29Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half false true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def box_111011100 : RayRectangle := box_11101110.half true false

private def pw503 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (6645509/8388608:ℚ) (6912936675030,6912936675050) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (3315963/8388608:ℚ) (2296851724102,2296851724127) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (8558843/8388608:ℚ) (10323549651200,10323549651205) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (4888827/8388608:ℚ) (4249616130592,4249616130620) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw290,pw503,![pw504,pw505,pw506,pw507]⟩

private def pw508 := cornerPower qLo qHi (13792841/16777216:ℚ) (7331170443703,7331170443721) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (8227255/16777216:ℚ) (3232285236038,3232285236066) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (16615863/16777216:ℚ) (9847997352001,9847997352005) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (11372983/16777216:ℚ) (5399906059961,5399906059986) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw3,pw503,![pw508,pw509,pw510,pw511]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw144.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011100 : Fin 3 → ℚ := ![(-3917739/2097152:ℚ), (14296969/2097152:ℚ), (1468443/524288:ℚ)]

private def mixed_111011100 : ℚ := (-1015651/131072:ℚ)

private def form_111011100 : CornerBilinear := cornerBilinearOf 0 shift_111011100 mixed_111011100

private theorem check_111011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011100) (cross:=mixed_111011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011100) (ps:=profiles) box_111011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt118 pt116 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw16,pw57,pw144] (by decide +kernel) (gx:=gap30Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_111011101 : RayRectangle := box_11101110.half true true

private def pw512 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1733599/2097152:ℚ) (7395257517137,7395257517155) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (887841/2097152:ℚ) (2560600814283,2560600814309) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (2198561/2097152:ℚ) (10777186022022,10777186022031) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (1149985/2097152:ℚ) (3858544183442,3858544183470) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw290,pw512,![pw513,pw514,pw515,pw516]⟩

private def pw517 := cornerPower qLo qHi (14616131/16777216:ℚ) (8036752744012,8036752744027) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (8452541/16777216:ℚ) (3373688479174,3373688479202) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (16841149/16777216:ℚ) (10060465507488,10060465507491) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (10549693/16777216:ℚ) (4793598300074,4793598300101) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw3,pw512,![pw517,pw518,pw519,pw520]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw63.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011101 : Fin 3 → ℚ := ![(-5461003/8388608:ℚ), (3738461/1048576:ℚ), (341531/262144:ℚ)]

private def mixed_111011101 : ℚ := (-61379/16384:ℚ)

private def form_111011101 : CornerBilinear := cornerBilinearOf 0 shift_111011101 mixed_111011101

private theorem check_111011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011101) (cross:=mixed_111011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011101) (ps:=profiles) box_111011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt120 pt119 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw58,pw143,pw289] (by decide +kernel) (gx:=gap30Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_11101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_split box_11101110 true check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half true true

private def pw521 := cornerPower qLo qHi (15759997/16777216:ℚ) (9056209286369,9056209286378) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (9405827/16777216:ℚ) (3996341685019,3996341685046) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (17794435/16777216:ℚ) (10977879721389,10977879721399) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw521,pw522,pw523,pw522]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw81.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101111 : Fin 3 → ℚ := ![(4979917/8388608:ℚ), (496963/2097152:ℚ), (-31359/262144:ℚ)]

private def mixed_11101111 : ℚ := (15073/262144:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 0 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt117 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw49,pw47,pw116] (by decide +kernel) (gx:=gap30Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw524 := cornerPower qLo qHi (11838453/16777216:ℚ) (5754361555612,5754361555636) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (9133067/16777216:ℚ) (3814224476710,3814224476738) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (13327371/16777216:ℚ) (6942929041771,6942929041791) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (17521675/16777216:ℚ) (10712371280319,10712371280327) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw422,pw3,![pw524,pw525,pw526,pw527]⟩

private def pw528 := cornerPower qLo qHi (25746145/33554432:ℚ) (6571576831507,6571576831529) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (20391199/33554432:ℚ) (4541102581340,4541102581368) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (28779807/33554432:ℚ) (7840490030695,7840490030711) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (32974111/33554432:ℚ) (9727272052542,9727272052547) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw422,pw435,![pw528,pw529,pw530,pw531]⟩

private def shift_1111000 : Fin 3 → ℚ := ![(12309335/16777216:ℚ), (550281/4194304:ℚ), (-257627/2097152:ℚ)]

private def mixed_1111000 : ℚ := (23795/131072:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt111 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw36,pw93,pw143] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw532 := cornerPower qLo qHi (24076677/33554432:ℚ) (5909113797885,5909113797909) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (17866363/33554432:ℚ) (3682764848522,3682764848550) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (30449275/33554432:ℚ) (8573486716822,8573486716834) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw435,pw435,![pw532,pw533,pw534,pw534]⟩

private def pw535 := cornerPower qLo qHi (13110221/16777216:ℚ) (6764486768004,6764486768025) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (9958451/16777216:ℚ) (4374832683468,4374832683495) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (16249907/16777216:ℚ) (9506444772436,9506444772442) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (14152755/16777216:ℚ) (7636681926634,7636681926651) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw435,pw422,![pw535,pw536,pw537,pw538]⟩

private def shift_11110010 : Fin 3 → ℚ := ![(3519083/2097152:ℚ), (-712377/524288:ℚ), (-1747309/1048576:ℚ)]

private def mixed_11110010 : ℚ := (689601/262144:ℚ)

private def form_11110010 : CornerBilinear := cornerBilinearOf 0 shift_11110010 mixed_11110010

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110010) (cross:=mixed_11110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110010) (ps:=profiles) box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt116 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw418,pw48,pw110] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw539 := cornerPower qLo qHi (27664781/33554432:ℚ) (7364516425111,7364516425129) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (22666867/33554432:ℚ) (5370173682076,5370173682102) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (31055475/33554432:ℚ) (8845587677794,8845587677805) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw422,pw422,![pw539,pw540,pw541,pw541]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(17394929/16777216:ℚ), (-697961/2097152:ℚ), (-586129/1048576:ℚ)]

private def mixed_11110011 : ℚ := (225129/262144:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt126 pt124 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw289,pw93,pw48] (by decide +kernel) (gx:=gap34Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw542 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw0,pw422,![pw542,pw543,pw543,pw544]⟩

private def shift_111101 : Fin 3 → ℚ := ![(4341841/8388608:ℚ), (829215/2097152:ℚ), (19111/131072:ℚ)]

private def mixed_111101 : ℚ := (-135041/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt127 pt97 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw100,pw110,pw288] (by decide +kernel) (gx:=gap35Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw545 := cornerPower qLo qHi (29684709/33554432:ℚ) (8234797023864,8234797023878) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (20646939/33554432:ℚ) (4631701627970,4631701627997) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (33229851/33554432:ℚ) (9847116692304,9847116692308) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (24841243/33554432:ℚ) (6209277015991,6209277016014) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw435,pw512,![pw545,pw546,pw547,pw548]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw144.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111000 : Fin 3 → ℚ := ![(815183/524288:ℚ), (-106443/262144:ℚ), (-1575075/1048576:ℚ)]

private def mixed_11111000 : ℚ := (356607/262144:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 0 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt121 pt126 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw57,pw100] (by decide +kernel) (gx:=gap33Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half true false

private def pw549 := cornerPower qLo qHi (27578647/33554432:ℚ) (7328207384778,7328207384796) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (20655849/33554432:ℚ) (4634870001704,4634870001731) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (33238761/33554432:ℚ) (9851301846297,9851301846301) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (26947305/33554432:ℚ) (7064099432250,7064099432270) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw435,pw503,![pw549,pw550,pw551,pw552]⟩

private def pw553 := cornerPower qLo qHi (28725463/33554432:ℚ) (7817037703729,7817037703745) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (23703337/33554432:ℚ) (5764546215613,5764546215637) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (32091945/33554432:ℚ) (9318046421880,9318046421887) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (29994793/33554432:ℚ) (8371551451549,8371551451562) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw422,pw503,![pw553,pw554,pw555,pw556]⟩

private def shift_111110010 : Fin 3 → ℚ := ![(31928309/16777216:ℚ), (-2917463/2097152:ℚ), (-449311/262144:ℚ)]

private def mixed_111110010 : ℚ := (297523/131072:ℚ)

private def form_111110010 : CornerBilinear := cornerBilinearOf 0 shift_111110010 mixed_111110010

private theorem check_111110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110010) (cross:=mixed_111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110010) (ps:=profiles) box_111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt130 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw19,pw48,pw110] (by decide +kernel) (gx:=gap34Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_111110011 : RayRectangle := box_11111001.half true true

private def pw557 := cornerPower qLo qHi (14995937/16777216:ℚ) (8370260229878,8370260229891) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (12267039/16777216:ℚ) (6088026883469,6088026883492) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (16461343/16777216:ℚ) (9703238771162,9703238771167) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (14364191/16777216:ℚ) (7818296748470,7818296748486) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw422,pw512,![pw557,pw558,pw559,pw560]⟩

private def shift_111110011 : Fin 3 → ℚ := ![(38444385/8388608:ℚ), (-9965127/2097152:ℚ), (-5255741/1048576:ℚ)]

private def mixed_111110011 : ℚ := (839651/131072:ℚ)

private def form_111110011 : CornerBilinear := cornerBilinearOf 0 shift_111110011 mixed_111110011

private theorem check_111110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110011) (cross:=mixed_111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110011) (ps:=profiles) box_111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt129 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw144,pw48,pw35] (by decide +kernel) (gx:=gap34Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_11111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_split box_11111001 true check_111110010 check_111110011

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw561 := cornerPower qLo qHi (32949175/33554432:ℚ) (9715615565952,9715615565957) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (21576777/33554432:ℚ) (4966635988514,4966635988540) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (34159689/33554432:ℚ) (10287401145640,10287401145644) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw435,pw0,![pw561,pw562,pw563,pw562]⟩

private def shift_11111010 : Fin 3 → ℚ := ![(-10989843/8388608:ℚ), (8481843/2097152:ℚ), (929089/524288:ℚ)]

private def mixed_11111010 : ℚ := (-488367/131072:ℚ)

private def form_11111010 : CornerBilinear := cornerBilinearOf 0 shift_11111010 mixed_11111010

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111010) (cross:=mixed_11111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111010) (ps:=profiles) box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt129 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw116,pw143,pw144] (by decide +kernel) (gx:=gap33Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw564 := cornerPower qLo qHi (16809817/16777216:ℚ) (10030816031428,10030816031431) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (12550311/16777216:ℚ) (6312349774145,6312349774168) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (16744615/16777216:ℚ) (9969218976718,9969218976721) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw422,pw0,![pw564,pw565,pw566,pw565]⟩

private def shift_11111011 : Fin 3 → ℚ := ![(-77231/1048576:ℚ), (4333045/2097152:ℚ), (162289/524288:ℚ)]

private def mixed_11111011 : ℚ := (-181647/131072:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt133 pt132 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw144,pw57,pw81] (by decide +kernel) (gx:=gap34Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw567 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw0,pw512,![pw567,pw568,pw568,pw569]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(8433001/8388608:ℚ), (-402699/4194304:ℚ), (-132243/262144:ℚ)]

private def mixed_1111110 : ℚ := (276001/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 0 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt132 pt128 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw35,pw48,pw153] (by decide +kernel) (gx:=gap35Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw570 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (31797811/33554432:ℚ) (9183048901246,9183048901254) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (24825293/33554432:ℚ) (6202959216801,6202959216824) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (33213901/33554432:ℚ) (9839626389216,9839626389220) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (26922445/33554432:ℚ) (7053773141076,7053773141096) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw422,pw570,![pw571,pw572,pw573,pw574]⟩

private def pw575 := cornerPower qLo qHi (3900205/4194304:ℚ) (8911664316447,8911664316457) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (3439827/4194304:ℚ) (7302941023621,7302941023640) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (3964115/4194304:ℚ) (9144222159982,9144222159991) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw512,pw512,![pw575,pw576,pw577,pw577]⟩

private def pw578 := cornerPower qLo qHi (32363519/33554432:ℚ) (9443334096116,9443334096122) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (28453889/33554432:ℚ) (7700228190171,7700228190187) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (32648193/33554432:ℚ) (9575327107518,9575327107524) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (30551041/33554432:ℚ) (8618946393792,8618946393804) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw512,pw570,![pw578,pw579,pw580,pw581]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw81.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(9178491/2097152:ℚ), (-4064713/1048576:ℚ), (-4621709/1048576:ℚ)]

private def mixed_111111100 : ℚ := (322029/65536:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw81,pw48,pw93] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw582 := cornerPower qLo qHi (33768551/33554432:ℚ) (10101328917448,10101328917452) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (29146009/33554432:ℚ) (7999200467062,7999200467077) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (33340313/33554432:ℚ) (9899048618672,9899048618676) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw512,pw0,![pw582,pw583,pw584,pw583]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw110.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(13303047/4194304:ℚ), (-4720421/2097152:ℚ), (-3273993/1048576:ℚ)]

private def mixed_111111101 : ℚ := (416791/131072:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt134 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw81,pw48,pw110] (by decide +kernel) (gx:=gap43Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw585 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw585,pw586,pw586,pw586]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(9832151/4194304:ℚ), (-3014941/2097152:ℚ), (-2063311/1048576:ℚ)]

private def mixed_11111111 : ℚ := (522409/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 0 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt139 pt135 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw93,pw48,pw57] (by decide +kernel) (gx:=gap42Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)], ![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (117/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(48119677/200000000:ℚ), (155066151/500000000:ℚ), (449269313/1000000000:ℚ)], ![(60310231/250000000:ℚ), (294478577/1000000000:ℚ), (464280499/1000000000:ℚ)], ![(108157369/500000000:ℚ), (334837251/1000000000:ℚ), (448848011/1000000000:ℚ)], ![(109013427/500000000:ℚ), (317015587/1000000000:ℚ), (464957559/1000000000:ℚ)], ![(42492589/200000000:ℚ), (337638261/1000000000:ℚ), (224949397/500000000:ℚ)], ![(6906031/31250000:ℚ), (312540449/1000000000:ℚ), (466466559/1000000000:ℚ)], ![(55277779/250000000:ℚ), (292895779/1000000000:ℚ), (97198621/200000000:ℚ)], ![(214822507/1000000000:ℚ), (159355633/500000000:ℚ), (466466227/1000000000:ℚ)], ![(39650867/200000000:ℚ), (79639913/250000000:ℚ), (483186013/1000000000:ℚ)], ![(99227469/500000000:ℚ), (315577701/1000000000:ℚ), (485967361/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip110110Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)], ![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (117/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(48119677/200000000:ℚ), (155066151/500000000:ℚ), (449269313/1000000000:ℚ)], ![(60310231/250000000:ℚ), (294478577/1000000000:ℚ), (464280499/1000000000:ℚ)], ![(108157369/500000000:ℚ), (334837251/1000000000:ℚ), (448848011/1000000000:ℚ)], ![(109013427/500000000:ℚ), (317015587/1000000000:ℚ), (464957559/1000000000:ℚ)], ![(42492589/200000000:ℚ), (337638261/1000000000:ℚ), (224949397/500000000:ℚ)], ![(6906031/31250000:ℚ), (312540449/1000000000:ℚ), (466466559/1000000000:ℚ)], ![(55277779/250000000:ℚ), (292895779/1000000000:ℚ), (97198621/200000000:ℚ)], ![(214822507/1000000000:ℚ), (159355633/500000000:ℚ), (466466227/1000000000:ℚ)], ![(39650867/200000000:ℚ), (79639913/250000000:ℚ), (483186013/1000000000:ℚ)], ![(99227469/500000000:ℚ), (315577701/1000000000:ℚ), (485967361/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip110110Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

