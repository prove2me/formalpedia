-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:14:37.757204+00:00
-- url     : https://prove2.me/submissions/9b1531da-b61c-430e-a338-6ecc30ccb423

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

namespace HlawkaSeamLowStrip0001Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)],![(33377373/125000000:ℚ), (368382639/1000000000:ℚ), (364598377/1000000000:ℚ)]⟩,
  ⟨![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(108955331/500000000:ℚ), (48567537/125000000:ℚ), (196774521/500000000:ℚ)]⟩,
  ⟨![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)],![(3537009/20000000:ℚ), (415305303/1000000000:ℚ), (407844247/1000000000:ℚ)]⟩,
  ⟨![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(54446403/250000000:ℚ), (73843917/200000000:ℚ), (412994803/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)],![(38697819/200000000:ℚ), (49289537/125000000:ℚ), (412194609/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)],![(19636093/100000000:ℚ), (75214553/200000000:ℚ), (85513261/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)],![(88675259/500000000:ℚ), (20482277/50000000:ℚ), (206501971/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)],![(118549897/1000000000:ℚ), (443621807/1000000000:ℚ), (54728537/125000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)],![(119125469/1000000000:ℚ), (440450597/1000000000:ℚ), (220211967/500000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def box_00000 : RayRectangle := box_0000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1670877/2097152:ℚ) (6975692006128,6975692006147) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2523427/2097152:ℚ) (13408151628179,13408151628208) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5656475/8388608:ℚ) (5354798499008,5354798499033) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (9023589/8388608:ℚ) (11226038310863,11226038310875) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (7753627/8388608:ℚ) (8827100354212,8827100354222) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (19096089/33554432:ℚ) (4092536142938,4092536142965) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (31235559/33554432:ℚ) (8927023971826,8927023971836) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (35873305/33554432:ℚ) (11117265733907,11117265733918) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (7629993/16777216:ℚ) (2868352739180,2868352739207) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (13341527/16777216:ℚ) (6954621145632,6954621145652) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (11824297/16777216:ℚ) (5743459464788,5743459464813) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (16018601/16777216:ℚ) (9292866195372,9292866195380) (by decide +kernel)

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

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_00000 : Fin 3 → ℚ := ![(6989533/8388608:ℚ), (1838781/8388608:ℚ), (315115/2097152:ℚ)]

private def mixed_00000 : ℚ := (272029/2097152:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 0 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half true true

private def pw23 := cornerPower qLo qHi (2038309/4194304:ℚ) (3186315587081,3186315587108) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4253147/4194304:ℚ) (10223269221767,10223269221772) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4135461/4194304:ℚ) (9778555602315,9778555602320) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (5759981/16777216:ℚ) (1836977095970,1836977095994) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (11017235/16777216:ℚ) (5134650713399,5134650713425) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (14148589/16777216:ℚ) (7633119347029,7633119347046) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw26,pw27,pw28,pw28]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00001 : Fin 3 → ℚ := ![(5297357/4194304:ℚ), (4380453/4194304:ℚ), (758421/1048576:ℚ)]

private def mixed_00001 : ℚ := (644851/524288:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 0 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw22,pw30,pw31] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 true check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw32 := cornerPower qLo qHi (15378353/33554432:ℚ) (2903696370253,2903696370281) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (26564687/33554432:ℚ) (6905787023793,6905787023814) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (40544177/33554432:ℚ) (13497396176246,13497396176276) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw32,pw33,pw32,pw34]⟩

private def pw35 := cornerPower qLo qHi (3947627/16777216:ℚ) (1009334839839,1009334839858) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (8635285/16777216:ℚ) (3490023186392,3490023186420) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (12336235/16777216:ℚ) (6142546420809,6142546420832) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (16530539/16777216:ℚ) (9767965661811,9767965661816) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_00010 : Fin 3 → ℚ := ![(13657691/16777216:ℚ), (20707/131072:ℚ), (998537/8388608:ℚ)]

private def mixed_00010 : ℚ := (23257/524288:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw21,pw41,pw20] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw42 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (10028051/33554432:ℚ) (1474464422311,1474464422333) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (23526381/33554432:ℚ) (5696486580846,5696486580870) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (43582483/33554432:ℚ) (15135320953378,15135320953423) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw42,pw0,![pw43,pw44,pw43,pw45]⟩

private def pw46 := cornerPower qLo qHi (2217777/16777216:ℚ) (404698646192,404698646203) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (6170831/16777216:ℚ) (2048943312618,2048943312643) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (10606385/16777216:ℚ) (4834490845167,4834490845194) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (18994993/16777216:ℚ) (12174747882072,12174747882091) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw46,pw47,pw48,pw49]⟩

private def gap4Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_00011 : Fin 3 → ℚ := ![(15620273/16777216:ℚ), (1312603/2097152:ℚ), (2796111/8388608:ℚ)]

private def mixed_00011 : ℚ := (945301/1048576:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw19,pw18,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw52 := cornerPower qLo qHi (8876259/33554432:ℚ) (1215213469181,1215213469201) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33066781/33554432:ℚ) (9770636400436,9770636400441) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (34042083/33554432:ℚ) (10231321857798,10231321857803) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw52,pw53,pw54,pw52]⟩

private def pw55 := cornerPower qLo qHi (7717383/33554432:ℚ) (973532361267,973532361285) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (17448441/33554432:ℚ) (3547164494885,3547164494913) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (32883207/33554432:ℚ) (9684803300797,9684803300802) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (24494599/33554432:ℚ) (6072507035515,6072507035538) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(11580389/8388608:ℚ), (5428683/4194304:ℚ), (4019359/4194304:ℚ)]

private def mixed_00100 : ℚ := (1813817/1048576:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw59,pw59,pw41] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw60 := cornerPower qLo qHi (7054401/33554432:ℚ) (844347353386,844347353404) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (30694335/33554432:ℚ) (8683107249612,8683107249623) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (36414529/33554432:ℚ) (11384277786773,11384277786786) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (913149/8388608:ℚ) (297472030075,297472030085) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (4329731/8388608:ℚ) (3505523068449,3505523068477) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (8253181/8388608:ℚ) (9745332112966,9745332112970) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (5107453/8388608:ℚ) (4554739350493,4554739350520) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(10720291/16777216:ℚ), (1371937/4194304:ℚ), (-1052641/524288:ℚ)]

private def mixed_001010 : ℚ := (-2242929/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw30,pw22,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw70 := cornerPower qLo qHi (1331541/8388608:ℚ) (540858219381,540858219395) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (7057067/8388608:ℚ) (7603678478128,7603678478145) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (9720149/8388608:ℚ) (12630213460951,12630213460974) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw42,![pw70,pw71,pw72,pw70]⟩

private def pw73 := cornerPower qLo qHi (41269/2097152:ℚ) (19771723205,19771723209) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1007307/2097152:ℚ) (3127807898533,3127807898560) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (2138421/2097152:ℚ) (10313688629108,10313688629113) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1089845/2097152:ℚ) (3543646245827,3543646245855) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw73,pw74,pw75,pw76]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(3192915/4194304:ℚ), (930687/2097152:ℚ), (-2159195/2097152:ℚ)]

private def mixed_001011 : ℚ := (-1264055/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw21,pw78,pw79] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw80 := cornerPower qLo qHi (4400341/33554432:ℚ) (399618277835,399618277847) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (12376875/33554432:ℚ) (2058216743487,2058216743512) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (29566165/33554432:ℚ) (8182736224008,8182736224022) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw80,pw81,pw82,pw82]⟩

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(3668317/4194304:ℚ), (37029/131072:ℚ), (1007057/4194304:ℚ)]

private def mixed_001100 : ℚ := (153833/524288:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt11 pt7 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw29,pw30,pw30] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw84 := cornerPower qLo qHi (627823/16777216:ℚ) (54757608025,54757608030) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (3566481/16777216:ℚ) (859299278757,859299278774) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (13210735/16777216:ℚ) (6846870627511,6846870627532) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (17405039/16777216:ℚ) (10599569891092,10599569891100) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_001101 : Fin 3 → ℚ := ![(7426477/8388608:ℚ), (682307/2097152:ℚ), (253599/1048576:ℚ)]

private def mixed_001101 : ℚ := (315005/1048576:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt16 pt9 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw88,pw89,pw90] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw91 := cornerPower qLo qHi (337279/4194304:ℚ) (184072174805,184072174813) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1235585/4194304:ℚ) (1441192753107,1441192753129) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (4007295/4194304:ℚ) (9302595293449,9302595293457) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (3483007/4194304:ℚ) (7448772633205,7448772633223) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw91,pw92,pw93,pw94]⟩

private def shift_0011100 : Fin 3 → ℚ := ![(19181653/16777216:ℚ), (2801309/2097152:ℚ), (2757721/2097152:ℚ)]

private def mixed_0011100 : ℚ := (1181339/262144:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw88,pw30,pw89] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw95 := cornerPower qLo qHi (125123/8388608:ℚ) (12743812573,12743812577) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2222275/8388608:ℚ) (1218001028581,1218001028601) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (8263485/8388608:ℚ) (9764623286438,9764623286442) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (6166333/8388608:ℚ) (6139730019090,6139730019113) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw95,pw96,pw97,pw98]⟩

private def shift_0011101 : Fin 3 → ℚ := ![(1889491/2097152:ℚ), (758377/1048576:ℚ), (-327001/524288:ℚ)]

private def mixed_0011101 : ℚ := (-6451/16384:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw88,pw59,pw41] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw99 := cornerPower qLo qHi (1380471/16777216:ℚ) (190898664941,190898664949) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (4910985/16777216:ℚ) (1426728102939,1426728102961) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (13963383/16777216:ℚ) (7475360400390,7475360400408) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16060535/16777216:ℚ) (9331453341507,9331453341515) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1250077/33554432:ℚ) (54373185010,54373185015) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (7138531/33554432:ℚ) (860362858106,860362858123) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (30610205/33554432:ℚ) (8645416186423,8645416186435) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw103,pw104,pw105,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw107 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_00111100 : Fin 3 → ℚ := ![(15259517/16777216:ℚ), (840241/2097152:ℚ), (777531/2097152:ℚ)]

private def mixed_00111100 : ℚ := (47811/65536:ℚ)

private def form_00111100 : CornerBilinear := cornerBilinearOf 0 shift_00111100 mixed_00111100

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100) (cross:=mixed_00111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100) (ps:=profiles) box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw107,pw31,pw31] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw108 := cornerPower qLo qHi (41691/16777216:ℚ) (744189782,744189785) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2055461/16777216:ℚ) (358768499390,358768499401) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (14721755/16777216:ℚ) (8128998381444,8128998381458) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (16818907/16777216:ℚ) (10039414573734,10039414573737) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw42,pw17,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00111101 : Fin 3 → ℚ := ![(7844167/8388608:ℚ), (634529/1048576:ℚ), (115611/262144:ℚ)]

private def mixed_00111101 : ℚ := (338601/262144:ℚ)

private def form_00111101 : CornerBilinear := cornerBilinearOf 0 shift_00111101 mixed_00111101

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111101) (cross:=mixed_00111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111101) (ps:=profiles) box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw113,pw21,pw114] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw115 := cornerPower qLo qHi (1553435/33554432:ℚ) (76724842240,76724842245) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (8932325/33554432:ℚ) (1227401739066,1227401739087) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (33010715/33554432:ℚ) (9744392159224,9744392159228) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (26719259/33554432:ℚ) (6969583425365,6969583425385) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw67,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (572201/33554432:ℚ) (15756773014,15756773018) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (5719255/33554432:ℚ) (605477879941,605477879955) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (32029481/33554432:ℚ) (9289316778302,9289316778310) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (29932329/33554432:ℚ) (8343936506511,8343936506525) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw67,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw124.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111100 : Fin 3 → ℚ := ![(4039307/4194304:ℚ), (1582839/2097152:ℚ), (837621/1048576:ℚ)]

private def mixed_001111100 : ℚ := (466921/131072:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw113,pw30,pw21] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw125 := cornerPower qLo qHi (600567/33554432:ℚ) (17012645868,17012645872) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (4794871/33554432:ℚ) (457877747639,457877747651) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (32953865/33554432:ℚ) (9717807541429,9717807541434) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (28759561/33554432:ℚ) (7831749774199,7831749774215) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw17,pw42,![pw125,pw126,pw127,pw128]⟩

private def gap8Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111101 : Fin 3 → ℚ := ![(8038287/8388608:ℚ), (1997077/2097152:ℚ), (756967/1048576:ℚ)]

private def mixed_001111101 : ℚ := (881159/131072:ℚ)

private def form_001111101 : CornerBilinear := cornerBilinearOf 0 shift_001111101 mixed_001111101

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111101) (cross:=mixed_001111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111101) (ps:=profiles) box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt19 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw69,pw30,pw89] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw129 := cornerPower qLo qHi (15155/2097152:ℚ) (4040899496,4040899499) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (146227/2097152:ℚ) (146834687963,146834687970) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1950925/2097152:ℚ) (8917622444689,8917622444698) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (2081997/2097152:ℚ) (9885705534138,9885705534142) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw42,pw67,![pw129,pw130,pw131,pw132]⟩

private def shift_001111110 : Fin 3 → ℚ := ![(8104437/8388608:ℚ), (1634485/2097152:ℚ), (361357/524288:ℚ)]

private def mixed_001111110 : ℚ := (176007/65536:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 0 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw77,pw31,pw59] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw133 := cornerPower qLo qHi (5177/2097152:ℚ) (736424564,736424567) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (256967/2097152:ℚ) (358844579958,358844579969) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1971257/2097152:ℚ) (9065372444445,9065372444454) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw133,pw134,pw135,pw135]⟩

private def pw136 := cornerPower qLo qHi (909847/33554432:ℚ) (32863214188,32863214192) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (3006999/33554432:ℚ) (218558127554,218558127562) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (32644585/33554432:ℚ) (9573649980511,9573649980517) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (30547433/33554432:ℚ) (8617333154893,8617333154905) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw141 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_0011111110 : Fin 3 → ℚ := ![(15558089/16777216:ℚ), (23103/32768:ℚ), (117993/524288:ℚ)]

private def mixed_0011111110 : ℚ := (180089/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw141,pw30,pw31] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw142 := cornerPower qLo qHi (263751/33554432:ℚ) (4616980211,4616980215) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (3409479/33554432:ℚ) (266706851394,266706851403) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (32242105/33554432:ℚ) (9387244756006,9387244756013) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (31193529/33554432:ℚ) (8907992831366,8907992831376) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw67,pw123,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (25107/1048576:ℚ) (26982656847,26982656851) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (57875/1048576:ℚ) (101378195582,101378195588) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (990701/1048576:ℚ) (9139429460542,9139429460551) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1023469/1048576:ℚ) (9623164731566,9623164731571) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw42,pw123,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw140.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111110 : Fin 3 → ℚ := ![(963303/1048576:ℚ), (147271/524288:ℚ), (-2291/32768:ℚ)]

private def mixed_00111111110 : ℚ := (-214361/32768:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw68,pw31,pw30] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw151 := cornerPower qLo qHi (574233/33554432:ℚ) (15845552370,15845552374) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2671385/33554432:ℚ) (181177790756,181177790764) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (31931623/33554432:ℚ) (9244373911241,9244373911249) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw123,pw123,![pw151,pw152,pw153,pw153]⟩

private def pw154 := cornerPower qLo qHi (633915/16777216:ℚ) (55602138438,55602138443) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1158203/16777216:ℚ) (144531072607,144531072614) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16143301/16777216:ℚ) (9407786613455,9407786613461) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (15619013/16777216:ℚ) (8928141492565,8928141492575) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw123,pw42,![pw154,pw155,pw156,pw157]⟩

private def gap10Cap : ℚ := 4*(pw150.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111110 : Fin 3 → ℚ := ![(15151403/16777216:ℚ), (166305/524288:ℚ), (-108405/262144:ℚ)]

private def mixed_001111111110 : ℚ := (-47501/16384:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw68,pw30,pw31] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def pw158 := cornerPower qLo qHi (1582889/33554432:ℚ) (79043313544,79043313549) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (31971543/33554432:ℚ) (9262698100905,9262698100913) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw158,pw158,pw159,pw159]⟩

private def shift_001111111111 : Fin 3 → ℚ := ![(15194327/16777216:ℚ), (209229/524288:ℚ), (-255177/524288:ℚ)]

private def mixed_001111111111 : ℚ := (-21467/4096:ℚ)

private def form_001111111111 : CornerBilinear := cornerBilinearOf 0 shift_001111111111 mixed_001111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111) (cross:=mixed_001111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111) (ps:=profiles) box_001111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt30 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw112,pw31,pw30] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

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

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw160 := cornerPower qLo qHi (4043/16777216:ℚ) (18432321,18432324) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (8392651/16777216:ℚ) (3335880004020,3335880004048) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (25161781/16777216:ℚ) (19010233378811,19010233378897) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw160,pw161,pw162,pw160]⟩

private def pw163 := cornerPower qLo qHi (4683565/33554432:ℚ) (441145978900,441145978912) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (45648083/33554432:ℚ) (16287939270048,16287939270104) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (12093651/33554432:ℚ) (1984068080086,1984068080111) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw163,pw163,pw164,pw165]⟩

private def gap11Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw166 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(3192915/4194304:ℚ), (930687/2097152:ℚ), (189695/524288:ℚ)]

private def mixed_0100 : ℚ := (-9619/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 0 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt34 pt15 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw41,pw166,pw88] (by decide +kernel) (gx:=gap0Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def box_010100 : RayRectangle := box_01010.half false false

private def pw167 := cornerPower qLo qHi (308773/8388608:ℚ) (53343757265,53343757270) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2405925/8388608:ℚ) (1381350701553,1381350701574) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (10176987/8388608:ℚ) (13583910894288,13583910894319) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (3885531/8388608:ℚ) (2952860234609,2952860234636) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (4125287/33554432:ℚ) (360757537533,360757537544) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (37817753/33554432:ℚ) (12087380448264,12087380448283) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (21040537/33554432:ℚ) (4772424669393,4772424669420) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw171,pw171,pw172,pw173]⟩

private def gap12Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010100 : Fin 3 → ℚ := ![(1889491/2097152:ℚ), (758377/1048576:ℚ), (-579945/2097152:ℚ)]

private def mixed_010100 : ℚ := (-1729399/1048576:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 0 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt36 pt19 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw16,pw20,pw18] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half false true

private def box_0101010 : RayRectangle := box_010101.half true false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def pw174 := cornerPower qLo qHi (2087777/33554432:ℚ) (122583201881,122583201888) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (6282081/33554432:ℚ) (702599450747,702599450763) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (35660959/33554432:ℚ) (11013145169956,11013145169966) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (23078047/33554432:ℚ) (5525391014937,5525391014962) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (936501/8388608:ℚ) (309619128044,309619128054) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (8500683/8388608:ℚ) (10212582983207,10212582983212) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (6403531/8388608:ℚ) (6518247383575,6518247383596) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw178,pw178,pw179,pw180]⟩

private def gap13Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_01010100 : Fin 3 → ℚ := ![(8038287/8388608:ℚ), (1997077/2097152:ℚ), (-2606437/2097152:ℚ)]

private def mixed_01010100 : ℚ := (-194769/32768:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 0 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt38 pt25 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw69,pw22,pw181] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half false true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw182 := cornerPower qLo qHi (1096625/16777216:ℚ) (132542617989,132542617996) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2145201/16777216:ℚ) (383909824880,383909824892) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (16729167/16777216:ℚ) (9954645606306,9954645606309) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (13583439/16777216:ℚ) (7155546969520,7155546969540) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw17,pw67,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (358205/4194304:ℚ) (202498949892,202498949901) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (4098243/4194304:ℚ) (9639439727015,9639439727020) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (3573955/4194304:ℚ) (7759396588402,7759396588418) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw186,pw186,pw187,pw188]⟩

private def gap14Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010100 : Fin 3 → ℚ := ![(15558089/16777216:ℚ), (23103/32768:ℚ), (-1270327/1048576:ℚ)]

private def mixed_0101010100 : ℚ := (-181555/32768:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 0 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt40 pt28 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw106,pw30,pw21] (by decide +kernel) (gx:=gap7Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def pw189 := cornerPower qLo qHi (4100627/33554432:ℚ) (357345508635,357345508646) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2003475/33554432:ℚ) (114831184537,114831184543) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33648109/33554432:ℚ) (10044284976067,10044284976071) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (27356653/33554432:ℚ) (7234933470375,7234933470393) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw67,pw17,![pw189,pw190,pw191,pw192]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw124.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101 : Fin 3 → ℚ := ![(7078203/8388608:ℚ), (58419/1048576:ℚ), (32839/262144:ℚ)]

private def mixed_0101010101 : ℚ := (317767/65536:ℚ)

private def form_0101010101 : CornerBilinear := cornerBilinearOf 0 shift_0101010101 mixed_0101010101

private theorem check_0101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101) (cross:=mixed_0101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101) (ps:=profiles) box_0101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw106,pw59,pw181] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def box_01010101100 : RayRectangle := box_0101010110.half false false

private def box_010101011000 : RayRectangle := box_01010101100.half true false

private def pw193 := cornerPower qLo qHi (224301/4194304:ℚ) (96427123453,96427123459) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (355373/4194304:ℚ) (199967339613,199967339621) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (4101075/4194304:ℚ) (9649999487947,9649999487952) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (3707859/4194304:ℚ) (8225197745030,8225197745044) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw67,pw123,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (1953963/33554432:ℚ) (110365953394,110365953400) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (32649045/33554432:ℚ) (9575723163312,9575723163317) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (30551893/33554432:ℚ) (8619327363369,8619327363380) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw123,pw123,![pw197,pw197,pw198,pw199]⟩

private def gap16Cap : ℚ := 4*(pw150.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101011000 : Fin 3 → ℚ := ![(15151403/16777216:ℚ), (166305/524288:ℚ), (36583/524288:ℚ)]

private def mixed_010101011000 : ℚ := (49607/4096:ℚ)

private def form_010101011000 : CornerBilinear := cornerBilinearOf 0 shift_010101011000 mixed_010101011000

private theorem check_010101011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011000) (cross:=mixed_010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011000) (ps:=profiles) box_010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt43 pt32 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw112,pw30,pw21] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_010101011001 : RayRectangle := box_01010101100.half true true

private def pw200 := cornerPower qLo qHi (2935483/33554432:ℚ) (210376980052,210376980060) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1886907/33554432:ℚ) (104423400435,104423400442) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (32716101/33554432:ℚ) (9606913385421,9606913385426) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (29570373/33554432:ℚ) (8184582158802,8184582158816) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw123,pw67,![pw200,pw201,pw202,pw203]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw140.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101011001 : Fin 3 → ℚ := ![(7777753/8388608:ℚ), (275021/524288:ℚ), (-11485/16384:ℚ)]

private def mixed_010101011001 : ℚ := (5607/1024:ℚ)

private def form_010101011001 : CornerBilinear := cornerBilinearOf 0 shift_010101011001 mixed_010101011001

private theorem check_010101011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011001) (cross:=mixed_010101011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011001) (ps:=profiles) box_010101011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt41 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw112,pw30,pw21] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_01010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101100 :=
  adaptiveCornerCheck_split box_01010101100 true check_010101011000 check_010101011001

private def box_01010101101 : RayRectangle := box_0101010110.half false true

private def box_010101011010 : RayRectangle := box_01010101101.half true false

private def box_0101010110100 : RayRectangle := box_010101011010.half false false

private def pw204 := cornerPower qLo qHi (727059/16777216:ℚ) (69096807964,69096807969) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (989203/16777216:ℚ) (112562172386,112562172392) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (16050157/16777216:ℚ) (9321898140143,9321898140150) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (15788013/16777216:ℚ) (9081738717077,9081738717086) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw150,pw42,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (532979/8388608:ℚ) (126716129396,126716129403) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (401907/8388608:ℚ) (81010258833,81010258839) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8117773/8388608:ℚ) (9493132302577,9493132302583) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (7724557/8388608:ℚ) (8774704076253,8774704076264) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw150,pw123,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw213 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw213.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010110100 : Fin 3 → ℚ := ![(7568405/8388608:ℚ), (4741/16384:ℚ), (-145175/524288:ℚ)]

private def mixed_0101010110100 : ℚ := (8335/8192:ℚ)

private def form_0101010110100 : CornerBilinear := cornerBilinearOf 0 shift_0101010110100 mixed_0101010110100

private theorem check_0101010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010110100) (cross:=mixed_0101010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010110100) (ps:=profiles) box_0101010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw112,pw30,pw31] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0101010110101 : RayRectangle := box_010101011010.half false true

private def box_01010101101010 : RayRectangle := box_0101010110101.half true false

private def pw214 := cornerPower qLo qHi (1788509/33554432:ℚ) (95925176952,95925176958) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (32290211/33554432:ℚ) (9409453419972,9409453419978) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (31241635/33554432:ℚ) (8929776418302,8929776418312) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw214,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (1978995/33554432:ℚ) (112615291294,112615291301) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (1454707/33554432:ℚ) (69141173330,69141173335) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (32099725/33554432:ℚ) (9321627041697,9321627041704) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (31575437/33554432:ℚ) (9081470217597,9081470217606) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw42,pw150,![pw217,pw218,pw219,pw220]⟩

private def gap19Cap : ℚ := 4*(pw212.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw212 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw212.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw212 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101101010 : Fin 3 → ℚ := ![(15194327/16777216:ℚ), (133373/262144:ℚ), (-66981/131072:ℚ)]

private def mixed_01010101101010 : ℚ := (-61715/4096:ℚ)

private def form_01010101101010 : CornerBilinear := cornerBilinearOf 0 shift_01010101101010 mixed_01010101101010

private theorem check_01010101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101101010) (cross:=mixed_01010101101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101101010) (ps:=profiles) box_01010101101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt33 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw124,pw31,pw31] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01010101101011 : RayRectangle := box_0101010110101.half true true

private def pw221 := cornerPower qLo qHi (289771/4194304:ℚ) (144705360829,144705360836) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (158699/4194304:ℚ) (55724665447,55724665452) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (4035605/4194304:ℚ) (9406972878295,9406972878301) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3904533/4194304:ℚ) (8927343322910,8927343322919) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw42,pw123,![pw221,pw222,pw223,pw224]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw213.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101101011 : Fin 3 → ℚ := ![(7568697/8388608:ℚ), (2107/8192:ℚ), (-77029/262144:ℚ)]

private def mixed_01010101101011 : ℚ := (2117/2048:ℚ)

private def form_01010101101011 : CornerBilinear := cornerBilinearOf 0 shift_01010101101011 mixed_01010101101011

private theorem check_01010101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101101011) (cross:=mixed_01010101101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101101011) (ps:=profiles) box_01010101101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw124,pw31,pw31] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0101010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010110101 :=
  adaptiveCornerCheck_split box_0101010110101 true check_01010101101010 check_01010101101011

private theorem check_010101011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011010 :=
  adaptiveCornerCheck_split box_010101011010 false check_0101010110100 check_0101010110101

private def box_010101011011 : RayRectangle := box_01010101101.half true true

private def pw225 := cornerPower qLo qHi (3017573/33554432:ℚ) (219777505119,219777505128) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (920421/33554432:ℚ) (33470609360,33470609365) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (32634011/33554432:ℚ) (9568735432945,9568735432951) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (30536859/33554432:ℚ) (8612605862264,8612605862276) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw42,pw67,![pw225,pw226,pw227,pw228]⟩

private def shift_010101011011 : Fin 3 → ℚ := ![(15158453/16777216:ℚ), (-7627/32768:ℚ), (-175117/524288:ℚ)]

private def mixed_010101011011 : ℚ := (282115/16384:ℚ)

private def form_010101011011 : CornerBilinear := cornerBilinearOf 0 shift_010101011011 mixed_010101011011

private theorem check_010101011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011011) (cross:=mixed_010101011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011011) (ps:=profiles) box_010101011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw124,pw30,pw21] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_01010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101101 :=
  adaptiveCornerCheck_split box_01010101101 true check_010101011010 check_010101011011

private theorem check_0101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010110 :=
  adaptiveCornerCheck_split box_0101010110 false check_01010101100 check_01010101101

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def pw229 := cornerPower qLo qHi (5189761/33554432:ℚ) (519069345180,519069345194) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (995457/33554432:ℚ) (37897396950,37897396955) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (32558975/33554432:ℚ) (9533887220964,9533887220970) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (28364671/33554432:ℚ) (7661995505304,7661995505321) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw42,pw17,![pw229,pw230,pw231,pw232]⟩

private def shift_0101010111 : Fin 3 → ℚ := ![(15931831/16777216:ℚ), (458461/262144:ℚ), (-280903/262144:ℚ)]

private def mixed_0101010111 : ℚ := (-937201/65536:ℚ)

private def form_0101010111 : CornerBilinear := cornerBilinearOf 0 shift_0101010111 mixed_0101010111

private theorem check_0101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010111) (cross:=mixed_0101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010111) (ps:=profiles) box_0101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw112,pw59,pw21] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half true true

private def box_01010110 : RayRectangle := box_0101011.half false false

private def pw233 := cornerPower qLo qHi (767981/4194304:ℚ) (678253750054,678253750069) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (243693/4194304:ℚ) (109970610149,109970610156) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (4474899/4194304:ℚ) (11080884501888,11080884501898) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2902035/4194304:ℚ) (5577938778576,5577938778601) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw233,pw234,pw235,pw236]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_01010110 : Fin 3 → ℚ := ![(14131163/16777216:ℚ), (799259/2097152:ℚ), (-330513/1048576:ℚ)]

private def mixed_01010110 : ℚ := (-180167/131072:ℚ)

private def form_01010110 : CornerBilinear := cornerBilinearOf 0 shift_01010110 mixed_01010110

private theorem check_01010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010110) (cross:=mixed_01010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010110) (ps:=profiles) box_01010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt37 pt39 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw141,pw90,pw237] (by decide +kernel) (gx:=gap5Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_01010111 : RayRectangle := box_0101011.half false true

private def pw238 := cornerPower qLo qHi (8389243/33554432:ℚ) (1111244423317,1111244423337) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (635/33554432:ℚ) (326782,326785) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33553797/33554432:ℚ) (9999700055831,9999700055834) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (25165189/33554432:ℚ) (6338104840752,6338104840774) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw238,pw239,pw240,pw241]⟩

private def shift_01010111 : Fin 3 → ℚ := ![(14786937/16777216:ℚ), (1455033/2097152:ℚ), (-551165/1048576:ℚ)]

private def mixed_01010111 : ℚ := (-400819/131072:ℚ)

private def form_01010111 : CornerBilinear := cornerBilinearOf 0 shift_01010111 mixed_01010111

private theorem check_01010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010111) (cross:=mixed_01010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010111) (ps:=profiles) box_01010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw68,pw22,pw181] (by decide +kernel) (gx:=gap6Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_split box_0101011 false check_01010110 check_01010111

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 true check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 false check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half true true

private def box_010110 : RayRectangle := box_01011.half false false

private def pw242 := cornerPower qLo qHi (9389433/33554432:ℚ) (1328435767435,1328435767456) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (1000825/33554432:ℚ) (38221812974,38221812978) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (40942215/33554432:ℚ) (13708020535745,13708020535777) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (15776391/33554432:ℚ) (3023715004101,3023715004128) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw242,pw243,pw244,pw245]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw246 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw247 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_010110 : Fin 3 → ℚ := ![(16841553/16777216:ℚ), (1559891/2097152:ℚ), (-2885515/4194304:ℚ)]

private def mixed_010110 : ℚ := (-1815673/1048576:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 0 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt35 pt37 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw113,pw246,pw247] (by decide +kernel) (gx:=gap3Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half false true

private def pw248 := cornerPower qLo qHi (15138997/33554432:ℚ) (2832391560463,2832391560490) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (1638219/33554432:ℚ) (83467066810,83467066816) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (35192651/33554432:ℚ) (10784798569469,10784798569478) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (18415435/33554432:ℚ) (3863755483103,3863755483131) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_010111 : Fin 3 → ℚ := ![(15137727/16777216:ℚ), (353989/1048576:ℚ), (-1277725/2097152:ℚ)]

private def mixed_010111 : ℚ := (-185701/131072:ℚ)

private def form_010111 : CornerBilinear := cornerBilinearOf 0 shift_010111 mixed_010111

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111) (cross:=mixed_010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111) (ps:=profiles) box_010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt55 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw68,pw252,pw18] (by decide +kernel) (gx:=gap4Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 false check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw253 := cornerPower qLo qHi (5280423/33554432:ℚ) (533514771804,533514771818) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (61828441/33554432:ℚ) (26345710612025,26345710612199) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw253,pw253,pw254,pw253]⟩

private def pw255 := cornerPower qLo qHi (2082837/4194304:ℚ) (3297342621039,3297342621067) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (14315/4194304:ℚ) (1230568659,1230568662) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (6305771/4194304:ℚ) (19083694245657,19083694245743) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw255,pw256,pw257,pw256]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw258 := cornerPower (2-qHi) (2-qLo) (32/59:ℚ) (7757534086310,7757534086364) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(26104097/16777216:ℚ), (10419923/8388608:ℚ), (-10297317/8388608:ℚ)]

private def mixed_0110 : ℚ := (-3353397/2097152:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt57 pt35 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw88,pw258,pw107] (by decide +kernel) (gx:=gap0Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw259 := cornerPower qLo qHi (6794267/8388608:ℚ) (7159801424377,7159801424396) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (1594341/8388608:ℚ) (719564574650,719564574666) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (9982949/8388608:ℚ) (13175707816751,13175707816778) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw42,pw0,![pw259,pw260,pw261,pw260]⟩

private def gap25Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw262 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def pw263 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(6838145/8388608:ℚ), (-501971/2097152:ℚ), (-3649463/8388608:ℚ)]

private def mixed_0111 : ℚ := (-14735/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt58 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw77,pw262,pw263] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw264 := cornerPower qLo qHi (3107453/33554432:ℚ) (230242988087,230242988096) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (13669763/33554432:ℚ) (2409251884737,2409251884763) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (53439101/33554432:ℚ) (20909111821204,20909111821311) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw264,pw265,pw264,pw266]⟩

private def pw267 := cornerPower qLo qHi (2196543/33554432:ℚ) (132858168410,132858168416) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (14580673/33554432:ℚ) (2668624348695,2668624348722) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (48135105/33554432:ℚ) (17716694400193,17716694400265) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw267,pw267,pw268,pw269]⟩

private def pw270 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw271 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(15620273/16777216:ℚ), (511253/2097152:ℚ), (2796111/8388608:ℚ)]

private def mixed_1000 : ℚ := (288501/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw270,pw247,pw271] (by decide +kernel) (gx:=gap11Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw272 := cornerPower qLo qHi (149065/33554432:ℚ) (1868852792,1868852795) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (8239543/33554432:ℚ) (1079980074899,1079980074919) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (16926281/33554432:ℚ) (3380396297520,3380396297547) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (42092105/33554432:ℚ) (14323222963269,14323222963307) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (2303643/33554432:ℚ) (143270936863,143270936870) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (22862181/33554432:ℚ) (5443699700426,5443699700451) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (39639397/33554432:ℚ) (13023120680895,13023120680921) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw276,pw276,pw277,pw278]⟩

private def pw279 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(7426477/8388608:ℚ), (1362215/4194304:ℚ), (253599/1048576:ℚ)]

private def mixed_100100 : ℚ := (22725/32768:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt17 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw107,pw19,pw279] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw280 := cornerPower qLo qHi (5589/4194304:ℚ) (277150991,277150994) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (529877/4194304:ℚ) (376647620238,376647620250) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (3140139/4194304:ℚ) (6320518817268,6320518817290) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (4713003/4194304:ℚ) (12029817323633,12029817323651) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (349373/8388608:ℚ) (64880901340,64880901345) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (6990659/8388608:ℚ) (7490584266311,7490584266329) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (9087811/8388608:ℚ) (11352935570709,11352935570722) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw284,pw284,pw285,pw286]⟩

private def pw287 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(7844167/8388608:ℚ), (217881/1048576:ℚ), (115611/262144:ℚ)]

private def mixed_10010100 : ℚ := (-45129/65536:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw77,pw89,pw287] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw288 := cornerPower qLo qHi (7533/1048576:ℚ) (4003351748,4003351751) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (73069/1048576:ℚ) (146693065297,146693065304) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (909971/1048576:ℚ) (7987486114864,7987486114879) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1106579/1048576:ℚ) (10890815554283,10890815554292) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw67,pw17,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (1200569/33554432:ℚ) (50999891577,50999891582) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (30256711/33554432:ℚ) (8487709913252,8487709913265) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (34451015/33554432:ℚ) (10426803683949,10426803683955) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw292,pw292,pw293,pw294]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(8104437/8388608:ℚ), (-135791/262144:ℚ), (361357/524288:ℚ)]

private def mixed_1001010100 : ℚ := (-633651/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw68,pw21,pw114] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def pw295 := cornerPower qLo qHi (2497569/33554432:ℚ) (162852323666,162852323673) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (400417/33554432:ℚ) (8948306806,8948306810) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (31056863/33554432:ℚ) (8846214295483,8846214295493) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (33154015/33554432:ℚ) (9811522017944,9811522017948) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw295,pw296,pw297,pw298]⟩

private def shift_1001010101 : Fin 3 → ℚ := ![(15194327/16777216:ℚ), (16737/131072:ℚ), (-291833/1048576:ℚ)]

private def mixed_1001010101 : ℚ := (43409/65536:ℚ)

private def form_1001010101 : CornerBilinear := cornerBilinearOf 0 shift_1001010101 mixed_1001010101

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101) (cross:=mixed_1001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101) (ps:=profiles) box_1001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt33 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw112,pw31,pw59] (by decide +kernel) (gx:=gap14Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pt69 : CornerPoint qLo qHi := ⟨pw17,pw42,![pw109,pw108,pw110,pw111]⟩

private def shift_100101011 : Fin 3 → ℚ := ![(1986625/2097152:ℚ), (-564777/1048576:ℚ), (74389/524288:ℚ)]

private def mixed_100101011 : ℚ := (-456917/131072:ℚ)

private def form_100101011 : CornerBilinear := cornerBilinearOf 0 shift_100101011 mixed_100101011

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011) (cross:=mixed_100101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011) (ps:=profiles) box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt65 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw112,pw21,pw22] (by decide +kernel) (gx:=gap15Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw85,pw84,pw86,pw87]⟩

private def shift_1001011 : Fin 3 → ℚ := ![(7844167/8388608:ℚ), (-115611/262144:ℚ), (891203/4194304:ℚ)]

private def mixed_1001011 : ℚ := (-763109/524288:ℚ)

private def form_1001011 : CornerBilinear := cornerBilinearOf 0 shift_1001011 mixed_1001011

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011) (cross:=mixed_1001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011) (ps:=profiles) box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt69 pt63 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw106,pw89,pw78] (by decide +kernel) (gx:=gap22Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def pw299 := cornerPower qLo qHi (12980475/33554432:ℚ) (2219562946597,2219562946623) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3796741/33554432:ℚ) (316292067207,316292067217) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (20573957/33554432:ℚ) (4605779526653,4605779526680) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (37351173/33554432:ℚ) (11851870697765,11851870697782) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw304 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(15491767/16777216:ℚ), (-1653209/4194304:ℚ), (2304243/4194304:ℚ)]

private def mixed_10011 : ℚ := (-3501905/2097152:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 0 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt70 pt61 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw303,pw39,pw19,pw304] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def pw305 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw305,pw305,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (22650043/33554432:ℚ) (5363857556054,5363857556080) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (10904389/33554432:ℚ) (1683847841702,1683847841726) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (44458821/33554432:ℚ) (15620508818425,15620508818474) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw42,![pw307,pw308,pw308,pw309]⟩

private def gap26Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw310 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw311 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(13466309/16777216:ℚ), (-20015/131072:ℚ), (5990085/16777216:ℚ)]

private def mixed_101 : ℚ := (-5300797/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw310,pw79,pw311] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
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

private def pw312 := cornerPower qLo qHi (1941849/33554432:ℚ) (109283432105,109283432111) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (893273/33554432:ℚ) (31919453188,31919453192) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (31612583/33554432:ℚ) (9098409196284,9098409196292) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (32661159/33554432:ℚ) (9581355061376,9581355061382) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw123,pw42,![pw312,pw313,pw314,pw315]⟩

private def pt75 : CornerPoint qLo qHi := ⟨pw123,pw123,![pw152,pw151,pw153,pw153]⟩

private def shift_110000000000 : Fin 3 → ℚ := ![(15194327/16777216:ℚ), (10333/32768:ℚ), (-210991/524288:ℚ)]

private def mixed_110000000000 : ℚ := (5743/16384:ℚ)

private def form_110000000000 : CornerBilinear := cornerBilinearOf 0 shift_110000000000 mixed_110000000000

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000) (cross:=mixed_110000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000) (ps:=profiles) box_110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt50 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw124,pw31,pw30] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw316 := cornerPower qLo qHi (853265/8388608:ℚ) (267150973958,267150973967) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (66833/8388608:ℚ) (4716728442,4716728445) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (8059631/8388608:ℚ) (9385592322633,9385592322640) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (7797487/8388608:ℚ) (8906372051331,8906372051341) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw123,pw67,![pw316,pw317,pw318,pw319]⟩

private def shift_110000000001 : Fin 3 → ℚ := ![(15158453/16777216:ℚ), (213341/524288:ℚ), (-175117/524288:ℚ)]

private def mixed_110000000001 : ℚ := (-21135/8192:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw124,pw30,pw31] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def pt77 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw134,pw133,pw135,pw135]⟩

private def shift_11000000001 : Fin 3 → ℚ := ![(15391087/16777216:ℚ), (-3929/65536:ℚ), (-279943/1048576:ℚ)]

private def mixed_11000000001 : ℚ := (-35673/8192:ℚ)

private def form_11000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000001 mixed_11000000001

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001) (cross:=mixed_11000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001) (ps:=profiles) box_11000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt68 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw140,pw31,pw30] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pt78 : CornerPoint qLo qHi := ⟨pw67,pw17,![pw120,pw119,pw121,pw122]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(15931831/16777216:ℚ), (-9527/16384:ℚ), (-280903/262144:ℚ)]

private def mixed_1100000001 : ℚ := (564405/65536:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw140,pw30,pw31] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def pt79 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw104,pw103,pw105,pw105]⟩

private def shift_110000001 : Fin 3 → ℚ := ![(1986625/2097152:ℚ), (-564777/1048576:ℚ), (-1318611/2097152:ℚ)]

private def mixed_110000001 : ℚ := (194077/131072:ℚ)

private def form_110000001 : CornerBilinear := cornerBilinearOf 0 shift_110000001 mixed_110000001

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001) (cross:=mixed_110000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001) (ps:=profiles) box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt78 pt69 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw124,pw31,pw59] (by decide +kernel) (gx:=gap15Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw320 := cornerPower qLo qHi (2474613/8388608:ℚ) (1444376601413,1444376601435) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (146827/8388608:ℚ) (16421195876,16421195880) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8011147/8388608:ℚ) (9296262078082,9296262078090) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (6438283/8388608:ℚ) (6574403673816,6574403673838) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw67,pw15,![pw320,pw321,pw322,pw323]⟩

private def shift_110000010 : Fin 3 → ℚ := ![(14786937/16777216:ℚ), (1498797/1048576:ℚ), (-551165/1048576:ℚ)]

private def mixed_110000010 : ℚ := (-979715/131072:ℚ)

private def form_110000010 : CornerBilinear := cornerBilinearOf 0 shift_110000010 mixed_110000010

private theorem check_110000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000010) (cross:=mixed_110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000010) (ps:=profiles) box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw140,pw30,pw89] (by decide +kernel) (gx:=gap14Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw324 := cornerPower qLo qHi (4992447/16777216:ℚ) (1464419636684,1464419636706) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (1299009/16777216:ℚ) (173354813188,173354813196) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (15979073/16777216:ℚ) (9256547079632,9256547079640) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (13881921/16777216:ℚ) (7406356559821,7406356559839) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw324,pw325,pw326,pw327]⟩

private def shift_110000011 : Fin 3 → ℚ := ![(4497317/4194304:ℚ), (-851767/524288:ℚ), (-3414879/2097152:ℚ)]

private def mixed_110000011 : ℚ := (666417/65536:ℚ)

private def form_110000011 : CornerBilinear := cornerBilinearOf 0 shift_110000011 mixed_110000011

private theorem check_110000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000011) (cross:=mixed_110000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000011) (ps:=profiles) box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw112,pw31,pw21] (by decide +kernel) (gx:=gap15Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pt82 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw100,pw99,pw101,pw102]⟩

private def shift_11000010 : Fin 3 → ℚ := ![(7844167/8388608:ℚ), (-115611/262144:ℚ), (-634529/1048576:ℚ)]

private def mixed_11000010 : ℚ := (338601/262144:ℚ)

private def form_11000010 : CornerBilinear := cornerBilinearOf 0 shift_11000010 mixed_11000010

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010) (cross:=mixed_11000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010) (ps:=profiles) box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt79 pt70 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw112,pw21,pw114] (by decide +kernel) (gx:=gap22Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw81,pw80,pw82,pw82]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(15459945/16777216:ℚ), (-877745/2097152:ℚ), (-1040669/2097152:ℚ)]

private def mixed_11000011 : ℚ := (145729/131072:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw106,pw31,pw31] (by decide +kernel) (gx:=gap22Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw328 := cornerPower qLo qHi (8504931/16777216:ℚ) (3406890995784,3406890995812) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1980829/16777216:ℚ) (338342248921,338342248932) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (16660893/16777216:ℚ) (9890331413245,9890331413248) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (10369437/16777216:ℚ) (4664431902951,4664431902977) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw328,pw329,pw330,pw331]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(15137727/16777216:ℚ), (776715/2097152:ℚ), (-1277725/2097152:ℚ)]

private def mixed_1100010 : ℚ := (-137607/262144:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt81 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw68,pw114,pw41] (by decide +kernel) (gx:=gap13Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw332 := cornerPower qLo qHi (19229061/33554432:ℚ) (4137795672836,4137795672864) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (5936763/33554432:ℚ) (642378389370,642378389385) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (31102587/33554432:ℚ) (8866865719823,8866865719833) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (22713979/33554432:ℚ) (5387875229117,5387875229143) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw332,pw333,pw334,pw335]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(16382053/16777216:ℚ), (-467611/2097152:ℚ), (-1501723/2097152:ℚ)]

private def mixed_1100011 : ℚ := (86391/262144:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw141,pw30,pw89] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def pt86 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw36,pw35,pw37,pw38]⟩

private def shift_110010 : Fin 3 → ℚ := ![(15491767/16777216:ℚ), (-1653209/4194304:ℚ), (-2003427/4194304:ℚ)]

private def mixed_110010 : ℚ := (476909/524288:ℚ)

private def form_110010 : CornerBilinear := cornerBilinearOf 0 shift_110010 mixed_110010

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010) (cross:=mixed_110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010) (ps:=profiles) box_110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt83 pt71 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw39,pw89,pw287] (by decide +kernel) (gx:=gap23Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_110011 : RayRectangle := box_11001.half true true

private def pt87 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw27,pw26,pw28,pw28]⟩

private def shift_110011 : Fin 3 → ℚ := ![(4558627/4194304:ℚ), (-2787677/4194304:ℚ), (-593271/524288:ℚ)]

private def mixed_110011 : ℚ := (1044143/524288:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 0 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw83,pw21,pw30] (by decide +kernel) (gx:=gap23Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw336 := cornerPower qLo qHi (14475135/16777216:ℚ) (7914221950433,7914221950448) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (4399233/16777216:ℚ) (1198376416038,1198376416058) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (19079297/16777216:ℚ) (12260501224555,12260501224574) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw336,pw337,pw338,pw337]⟩

private def shift_110100 : Fin 3 → ℚ := ![(6838145/8388608:ℚ), (8039/131072:ℚ), (-3649463/8388608:ℚ)]

private def mixed_110100 : ℚ := (97663/1048576:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 0 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw69,pw20,pw79] (by decide +kernel) (gx:=gap13Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half false true

private def pw339 := cornerPower qLo qHi (30458213/33554432:ℚ) (8577475837251,8577475837262) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (11484827/33554432:ℚ) (1828105047675,1828105047699) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (36650651/33554432:ℚ) (11501499582167,11501499582180) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw339,pw340,pw341,pw340]⟩

private def shift_110101 : Fin 3 → ℚ := ![(14638217/16777216:ℚ), (-833303/2097152:ℚ), (-266441/524288:ℚ)]

private def mixed_110101 : ℚ := (88907/131072:ℚ)

private def form_110101 : CornerBilinear := cornerBilinearOf 0 shift_110101 mixed_110101

private theorem check_110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101) (cross:=mixed_110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101) (ps:=profiles) box_110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw83,pw90,pw29] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def pw342 := cornerPower qLo qHi (33059781/33554432:ℚ) (9767358308927,9767358308931) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (17271867/33554432:ℚ) (3490438609019,3490438609047) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (34049083/33554432:ℚ) (10234656573160,10234656573165) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw342,pw343,pw344,pw343]⟩

private def shift_11011 : Fin 3 → ℚ := ![(11786557/16777216:ℚ), (592527/2097152:ℚ), (-3044385/8388608:ℚ)]

private def mixed_11011 : ℚ := (203841/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt89 pt87 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw88,pw22,pw41] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw345 := cornerPower qLo qHi (13622891/16777216:ℚ) (7188514752256,7188514752275) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (7348629/16777216:ℚ) (2702523193369,2702523193396) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (19931541/16777216:ℚ) (13139790767727,13139790767754) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw345,pw346,pw346,pw347]⟩

private def pw348 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_11100 : Fin 3 → ℚ := ![(13466309/16777216:ℚ), (-20015/131072:ℚ), (209853/4194304:ℚ)]

private def mixed_11100 : ℚ := (-76411/524288:ℚ)

private def form_11100 : CornerBilinear := cornerBilinearOf 0 shift_11100 mixed_11100

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100) (cross:=mixed_11100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100) (ps:=profiles) box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt86 pt73 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw50,pw18,pw348] (by decide +kernel) (gx:=gap24Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_11101 : RayRectangle := box_1110.half true true

private def pw349 := cornerPower qLo qHi (15860579/16777216:ℚ) (9147987327557,9147987327566) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (9305245/16777216:ℚ) (3928820135234,3928820135262) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (17693853/16777216:ℚ) (10879692634325,10879692634335) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw349,pw350,pw350,pw351]⟩

private def shift_11101 : Fin 3 → ℚ := ![(7267141/8388608:ℚ), (-234391/1048576:ℚ), (-107265/524288:ℚ)]

private def mixed_11101 : ℚ := (72131/524288:ℚ)

private def form_11101 : CornerBilinear := cornerBilinearOf 0 shift_11101 mixed_11101

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101) (cross:=mixed_11101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101) (ps:=profiles) box_11101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw263,pw41,pw20] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw352 := cornerPower qLo qHi (28235865/33554432:ℚ) (7606922134303,7606922134320) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (13707175/33554432:ℚ) (2419711085785,2419711085811) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (30484391/33554432:ℚ) (8589163285069,8589163285080) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (22095783/33554432:ℚ) (5157314529049,5157314529075) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw352,pw353,pw354,pw355]⟩

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw5,pw4,pw4,pw6]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11110 : Fin 3 → ℚ := ![(10244309/8388608:ℚ), (-2477237/4194304:ℚ), (-479411/524288:ℚ)]

private def mixed_11110 : ℚ := (1828197/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 0 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt93 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw29,pw21,pw114] (by decide +kernel) (gx:=gap24Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def pt95 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw2,pw1,pw1,pw1]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111 : Fin 3 → ℚ := ![(6250955/8388608:ℚ), (-1100203/8388608:ℚ), (-293263/1048576:ℚ)]

private def mixed_11111 : ℚ := (33965/131072:ℚ)

private def form_11111 : CornerBilinear := cornerBilinearOf 0 shift_11111 mixed_11111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111) (cross:=mixed_11111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111) (ps:=profiles) box_11111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt90 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw19,pw59,pw21] (by decide +kernel) (gx:=gap24Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 9 → Fin 4 → ℚ := ![![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)]]

def coeffs : Fin 9 → Fin 3 → ℚ := ![![(33377373/125000000:ℚ), (368382639/1000000000:ℚ), (364598377/1000000000:ℚ)], ![(108955331/500000000:ℚ), (48567537/125000000:ℚ), (196774521/500000000:ℚ)], ![(3537009/20000000:ℚ), (415305303/1000000000:ℚ), (407844247/1000000000:ℚ)], ![(54446403/250000000:ℚ), (73843917/200000000:ℚ), (412994803/1000000000:ℚ)], ![(38697819/200000000:ℚ), (49289537/125000000:ℚ), (412194609/1000000000:ℚ)], ![(19636093/100000000:ℚ), (75214553/200000000:ℚ), (85513261/200000000:ℚ)], ![(88675259/500000000:ℚ), (20482277/50000000:ℚ), (206501971/500000000:ℚ)], ![(118549897/1000000000:ℚ), (443621807/1000000000:ℚ), (54728537/125000000:ℚ)], ![(119125469/1000000000:ℚ), (440450597/1000000000:ℚ), (220211967/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 9, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamLowStrip0001Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowStrip0000Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)],![(10548557/40000000:ℚ), (373318083/1000000000:ℚ), (45370999/125000000:ℚ)]⟩,
  ⟨![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(108216329/500000000:ℚ), (368910173/1000000000:ℚ), (414657169/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (167/600:ℚ), (23/120:ℚ), (9/100:ℚ)],![(132271109/500000000:ℚ), (13217929/40000000:ℚ), (405009557/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (203/600:ℚ), (23/120:ℚ), (3/100:ℚ)],![(27051429/125000000:ℚ), (353393501/1000000000:ℚ), (430195067/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)],![(97121831/500000000:ℚ), (7792621/20000000:ℚ), (52015661/125000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)],![(39217943/200000000:ℚ), (1450337/3906250:ℚ), (432624013/1000000000:ℚ)]⟩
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (839921/4194304:ℚ) (781678502984,781678503001) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3354383/4194304:ℚ) (7017521277464,7017521277483) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5034225/4194304:ℚ) (13355012057249,13355012057278) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (540935/16777216:ℚ) (43242406349,43242406354) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16236281/16777216:ℚ) (9493813471327,9493813471334) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (17318151/16777216:ℚ) (10515825251505,10515825251511) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (19673901/33554432:ℚ) (4290535797693,4290535797721) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (13880531/33554432:ℚ) (2468393728568,2468393728595) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(3822683/16777216:ℚ), (-1814815/16777216:ℚ), (-2896685/16777216:ℚ)]

private def mixed_00 : ℚ := (-10611345/16777216:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 2 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw17 := cornerPower qLo qHi (11439767/33554432:ℚ) (1816750026591,1816750026615) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (5337449/33554432:ℚ) (542675652453,542675652466) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (22114665/33554432:ℚ) (5164301512725,5164301512751) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (28216983/33554432:ℚ) (7598861116147,7598861116164) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw17,pw18,pw19,pw20]⟩

private def pw21 := cornerPower qLo qHi (5280423/33554432:ℚ) (533514771804,533514771818) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (61828441/33554432:ℚ) (26345710612025,26345710612199) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw21,pw21,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (16335597/33554432:ℚ) (3195340446907,3195340446935) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (441619/33554432:ℚ) (10450994772,10450994775) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (50773267/33554432:ℚ) (19280190643068,19280190643156) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw23,pw24,pw25,pw24]⟩

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw27.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/59:ℚ) (7757534086310,7757534086364) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(11184109/16777216:ℚ), (-1969289/8388608:ℚ), (-156889/524288:ℚ)]

private def mixed_010 : ℚ := (-697277/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 2 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw31 := cornerPower qLo qHi (7230063/16777216:ℚ) (2633739839335,2633739839361) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1158545/16777216:ℚ) (144598721258,144598721265) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (17935761/16777216:ℚ) (11116389962790,11116389962801) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (12137201/16777216:ℚ) (5986212506664,5986212506688) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (4640015/16777216:ℚ) (1303986578965,1303986578986) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (13028623/16777216:ℚ) (6697878007878,6697878007899) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (3748593/16777216:ℚ) (929875083763,929875083781) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw34,pw35,pw36,pw37]⟩

private def gap3Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(3788107/8388608:ℚ), (77237/4194304:ℚ), (-2896685/16777216:ℚ)]

private def mixed_0110 : ℚ := (-790071/2097152:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 2 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw39,pw40,pw41] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw42 := cornerPower qLo qHi (26726789/33554432:ℚ) (6972696805669,6972696805689) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (6827643/33554432:ℚ) (801736355475,801736355492) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (40382075/33554432:ℚ) (13411964203629,13411964203658) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw42,pw43,pw44,pw43]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(5936221/8388608:ℚ), (-53047/524288:ℚ), (-5044799/16777216:ℚ)]

private def mixed_0111 : ℚ := (-144229/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 2 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt6 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw45,pw46,pw39] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw47 := cornerPower qLo qHi (6092751/16777216:ℚ) (2008004802151,2008004802176) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (19073073/16777216:ℚ) (12254162629740,12254162629760) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (14481359/16777216:ℚ) (7919616172097,7919616172112) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw47,pw48,pw47,pw49]⟩

private def pw50 := cornerPower qLo qHi (7099199/16777216:ℚ) (2558584657854,2558584657880) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (9678017/16777216:ℚ) (4181184560893,4181184560920) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1289409/16777216:ℚ) (171328655430,171328655438) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (15487807/16777216:ℚ) (8809561734225,8809561734236) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (18408989/33554432:ℚ) (3861612136147,3861612136175) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (31922659/33554432:ℚ) (9240261072439,9240261072447) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (1631773/33554432:ℚ) (82947128139,82947128144) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw54,pw55,pw56,pw54]⟩

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(454789/4194304:ℚ), (679195/1048576:ℚ), (-1225053/4194304:ℚ)]

private def mixed_1000 : ℚ := (1255543/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 2 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw58,pw59,pw60] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def pw61 := cornerPower qLo qHi (16599975/33554432:ℚ) (3277692188095,3277692188123) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (25343065/33554432:ℚ) (6409257577465,6409257577487) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (177241/33554432:ℚ) (2458929392,2458929395) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (24988583/33554432:ℚ) (6267750572281,6267750572303) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (5872041/8388608:ℚ) (5681827015257,5681827015282) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (4613719/8388608:ℚ) (3876879489869,3876879489897) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (2516567/8388608:ℚ) (1483380562933,1483380562955) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (3774889/8388608:ℚ) (2820704859687,2820704859714) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(2913105/8388608:ℚ), (380041/4194304:ℚ), (-2896685/16777216:ℚ)]

private def mixed_10010 : ℚ := (-706343/1048576:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 2 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt3 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw71,pw39,pw72] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw73 := cornerPower qLo qHi (20506323/33554432:ℚ) (4581804923873,4581804923900) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (21436717/33554432:ℚ) (4915634505130,4915634505156) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (4659501/33554432:ℚ) (437558916041,437558916053) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw73,pw74,pw75,pw73]⟩

private def pw76 := cornerPower qLo qHi (23505939/33554432:ℚ) (5688643549857,5688643549881) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (26825709/33554432:ℚ) (7013644243549,7013644243569) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1659885/33554432:ℚ) (85223430933,85223430939) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (15117331/33554432:ℚ) (2825969534492,2825969534519) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw80.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw80.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(739279/2097152:ℚ), (2043/2097152:ℚ), (-3445237/16777216:ℚ)]

private def mixed_100110 : ℚ := (-595301/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 2 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw15,pw81,pw38] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw82 := cornerPower qLo qHi (6781493/8388608:ℚ) (7138477588786,7138477588806) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (5801419/8388608:ℚ) (5573901285451,5573901285476) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1607115/8388608:ℚ) (728723612832,728723612848) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (2587189/8388608:ℚ) (1549898622869,1549898622891) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw82,pw83,pw84,pw85]⟩

private def gap9Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_100111 : Fin 3 → ℚ := ![(1850655/4194304:ℚ), (34781/262144:ℚ), (-768285/4194304:ℚ)]

private def mixed_100111 : ℚ := (-39887/65536:ℚ)

private def form_100111 : CornerBilinear := cornerBilinearOf 2 shift_100111 mixed_100111

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111) (cross:=mixed_100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111) (ps:=profiles) box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw14,pw86,pw87] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw88 := cornerPower qLo qHi (4545887/8388608:ℚ) (3786927786679,3786927786707) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (12231329/8388608:ℚ) (18179883608264,18179883608340) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw88,pw89,pw88,pw88]⟩

private def pw90 := cornerPower qLo qHi (24269339/33554432:ℚ) (5984233697041,5984233697064) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (42839525/33554432:ℚ) (14728421639190,14728421639231) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (7492123/33554432:ℚ) (928879982112,928879982130) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw90,pw91,pw92,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(2027425/8388608:ℚ), (1332977/4194304:ℚ), (-1066303/8388608:ℚ)]

private def mixed_1010 : ℚ := (4303/131072:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt12 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw93,pw57,pw94] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw95 := cornerPower qLo qHi (27056085/33554432:ℚ) (7109349755492,7109349755512) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (40052779/33554432:ℚ) (13239033949642,13239033949670) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1890261/33554432:ℚ) (104717744347,104717744353) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw95,pw96,pw97,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(-1606425/2097152:ℚ), (3574333/4194304:ℚ), (-10585731/16777216:ℚ)]

private def mixed_10110 : ℚ := (577551/524288:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw98,pw80,pw57] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw99 := cornerPower qLo qHi (15960821/16777216:ℚ) (9239794497851,9239794497859) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (17593611/16777216:ℚ) (10782161756704,10782161756713) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (816395/16777216:ℚ) (83029080356,83029080362) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw99,pw100,pw101,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(1819795/4194304:ℚ), (1796469/4194304:ℚ), (-2776543/8388608:ℚ)]

private def mixed_10111 : ℚ := (-311381/524288:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw60,pw102,pw103] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def pw104 := cornerPower qLo qHi (5400703/8388608:ℚ) (4976137781136,4976137781162) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (4036481/8388608:ℚ) (3136736499915,3136736499943) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2987905/8388608:ℚ) (1947263279129,1947263279153) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (4352127/8388608:ℚ) (3534306160037,3534306160065) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw69,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (22009067/33554432:ℚ) (5125271513177,5125271513203) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (11545365/33554432:ℚ) (1843401555846,1843401555870) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (19933973/33554432:ℚ) (4380777335818,4380777335845) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (13620459/33554432:ℚ) (2395493617144,2395493617170) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (376957/524288:ℚ) (5928018852926,5928018852949) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (212867/524288:ℚ) (2396338020180,2396338020206) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (278403/524288:ℚ) (3666909043979,3666909044007) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (180349/524288:ℚ) (1842635082214,1842635082238) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw26,pw69,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw116.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw116 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000 : Fin 3 → ℚ := ![(929569/2097152:ℚ), (168241/2097152:ℚ), (-2896685/16777216:ℚ)]

private def mixed_1100000 : ℚ := (-93635/262144:ℚ)

private def form_1100000 : CornerBilinear := cornerBilinearOf 2 shift_1100000 mixed_1100000

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000) (cross:=mixed_1100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000) (ps:=profiles) box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw27,pw87,pw13] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw117 := cornerPower qLo qHi (13104815/16777216:ℚ) (6760066307774,6760066307794) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7866705/16777216:ℚ) (3010668853956,3010668853983) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (4716207/16777216:ℚ) (1338086880501,1338086880522) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw117,pw118,pw118,pw119]⟩

private def pw120 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw120.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1100001 : Fin 3 → ℚ := ![(935449/2097152:ℚ), (26475/262144:ℚ), (-735061/4194304:ℚ)]

private def mixed_1100001 : ℚ := (-99515/262144:ℚ)

private def form_1100001 : CornerBilinear := cornerBilinearOf 2 shift_1100001 mixed_1100001

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001) (cross:=mixed_1100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001) (ps:=profiles) box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt14 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw57,pw121,pw121] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw122 := cornerPower qLo qHi (27184435/33554432:ℚ) (7162877822004,7162877822023) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (14758605/33554432:ℚ) (2720424099031,2720424099058) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (23147213/33554432:ℚ) (5551660767681,5551660767706) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2018611/33554432:ℚ) (116209230216,116209230222) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_110001 : Fin 3 → ℚ := ![(1928969/4194304:ℚ), (-1296789/4194304:ℚ), (-741629/4194304:ℚ)]

private def mixed_110001 : ℚ := (645265/524288:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 2 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt8 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw27,pw71,pw126] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw127 := cornerPower qLo qHi (377863/524288:ℚ) (5950616854710,5950616854734) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (277497/524288:ℚ) (3648013488442,3648013488470) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (179193/524288:ℚ) (1823950355846,1823950355870) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (214023/524288:ℚ) (2416996830796,2416996830822) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw116,pw26,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (6985459/8388608:ℚ) (7481754983964,7481754983982) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (5597453/8388608:ℚ) (5266510675441,5266510675467) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1927437/8388608:ℚ) (972006262403,972006262421) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2266867/8388608:ℚ) (1256964729019,1256964729040) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw116,pw12,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw135.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw135 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_11001000 : Fin 3 → ℚ := ![(7411/16384:ℚ), (34781/262144:ℚ), (-768285/4194304:ℚ)]

private def mixed_11001000 : ℚ := (-30199/65536:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 2 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw70,pw136,pw103] (by decide +kernel) (gx:=gap12Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw137 := cornerPower qLo qHi (24866447/33554432:ℚ) (6219265165065,6219265165087) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (17076593/33554432:ℚ) (3428099099487,3428099099514) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (12882289/33554432:ℚ) (2193011844852,2193011844878) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (12283535/33554432:ℚ) (2033669265125,2033669265149) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw69,pw26,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (449087/524288:ℚ) (7823985164358,7823985164374) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (337345/524288:ℚ) (4971490244133,4971490244159) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (140737/524288:ℚ) (1243741819119,1243741819139) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (121407/524288:ℚ) (984083189934,984083189952) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw69,pw12,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw145.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_11001001 : Fin 3 → ℚ := ![(240939/524288:ℚ), (552217/4194304:ℚ), (-1540357/8388608:ℚ)]

private def mixed_11001001 : ℚ := (-116517/262144:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 2 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw146,pw126,pw39] (by decide +kernel) (gx:=gap13Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw147 := cornerPower qLo qHi (28630301/33554432:ℚ) (7776032731565,7776032731581) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (21701347/33554432:ℚ) (5012159982628,5012159982654) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (13312739/33554432:ℚ) (2310283806690,2310283806716) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (3464477/33554432:ℚ) (273557815520,273557815529) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_1100101 : Fin 3 → ℚ := ![(-700481/2097152:ℚ), (-1135267/4194304:ℚ), (-1416477/16777216:ℚ)]

private def mixed_1100101 : ℚ := (727225/262144:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 2 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt25 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw151,pw27,pw59] (by decide +kernel) (gx:=gap11Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw152 := cornerPower qLo qHi (31255631/33554432:ℚ) (8936117840295,8936117840305) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (19076017/33554432:ℚ) (4085720227734,4085720227761) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2298801/33554432:ℚ) (142793935574,142793935581) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw152,pw153,pw153,pw154]⟩

private def shift_110011 : Fin 3 → ℚ := ![(608753/524288:ℚ), (1712079/2097152:ℚ), (-7687463/16777216:ℚ)]

private def mixed_110011 : ℚ := (-1650525/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 2 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt31 pt26 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw151,pw70,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw155 := cornerPower qLo qHi (30273779/33554432:ℚ) (8495299918563,8495299918575) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (11669261/33554432:ℚ) (1874853502325,1874853502349) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (36835085/33554432:ℚ) (11593369017150,11593369017164) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw155,pw156,pw157,pw156]⟩

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(5936221/8388608:ℚ), (480307/1048576:ℚ), (-5044799/16777216:ℚ)]

private def mixed_11010 : ℚ := (-636957/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt26 pt9 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw103,pw60,pw59] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw159 := cornerPower qLo qHi (33412437/33554432:ℚ) (9933010926691,9933010926694) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (16919211/33554432:ℚ) (3378158651356,3378158651383) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (33696427/33554432:ℚ) (10067155106040,10067155106043) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw159,pw160,pw161,pw160]⟩

private def pw162 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw163 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11011 : Fin 3 → ℚ := ![(2183363/4194304:ℚ), (-404715/2097152:ℚ), (-2314141/16777216:ℚ)]

private def mixed_11011 : ℚ := (466269/1048576:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 2 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw13,pw163,pw121] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw164 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (29591441/33554432:ℚ) (8193826426061,8193826426075) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (29128815/33554432:ℚ) (7991722415537,7991722415552) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3962991/33554432:ℚ) (338522704838,338522704849) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4425617/33554432:ℚ) (403262583465,403262583477) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw164,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (15298993/16777216:ℚ) (8639946988853,8639946988865) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (14061135/16777216:ℚ) (7558474288381,7558474288398) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3575375/16777216:ℚ) (862698169397,862698169414) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (618929/16777216:ℚ) (53533226957,53533226962) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw69,pw164,![pw169,pw170,pw171,pw172]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw27.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110000 : Fin 3 → ℚ := ![(-368273/1048576:ℚ), (1728835/4194304:ℚ), (-2708909/8388608:ℚ)]

private def mixed_1110000 : ℚ := (609051/524288:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 2 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt35 pt30 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw94,pw45,pw86] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw173 := cornerPower qLo qHi (16131305/16777216:ℚ) (9396708746313,9396708746320) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (13228823/16777216:ℚ) (6861735066837,6861735066858) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (4840215/16777216:ℚ) (1394278994259,1394278994280) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (645911/16777216:ℚ) (57279037076,57279037081) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw26,pw164,![pw173,pw174,pw175,pw176]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(5760201/2097152:ℚ), (4113777/4194304:ℚ), (-11914565/16777216:ℚ)]

private def mixed_1110001 : ℚ := (-1775891/524288:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 2 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt36 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw41,pw126,pw80] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw177 := cornerPower qLo qHi (16592737/16777216:ℚ) (9826281960064,9826281960068) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (16961695/16777216:ℚ) (10174839034911,10174839034916) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (2281631/16777216:ℚ) (423321601208,423321601220) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw69,pw0,![pw177,pw178,pw179,pw179]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw38.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010 : Fin 3 → ℚ := ![(465617/524288:ℚ), (1864103/4194304:ℚ), (-2911811/8388608:ℚ)]

private def mixed_1110010 : ℚ := (-257287/524288:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 2 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt21 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw30,pw102,pw81] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw180 := cornerPower qLo qHi (8492793/8388608:ℚ) (10197563332148,10197563332153) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (8284423/8388608:ℚ) (9803866815535,9803866815539) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1992967/8388608:ℚ) (1024902577440,1024902577459) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw180,pw181,pw182,pw182]⟩

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1110011 : Fin 3 → ℚ := ![(-1102125/1048576:ℚ), (363945/2097152:ℚ), (-219613/2097152:ℚ)]

private def mixed_1110011 : ℚ := (439463/262144:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 2 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw183,pw86,pw80] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw184 := cornerPower qLo qHi (16447439/16777216:ℚ) (9690251949119,9690251949124) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (12912689/16777216:ℚ) (6603659688690,6603659688711) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (8718385/16777216:ℚ) (3543404677254,3543404677282) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (4524081/16777216:ℚ) (1252725589229,1252725589250) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw12,pw164,![pw184,pw185,pw186,pw187]⟩

private def shift_111010 : Fin 3 → ℚ := ![(-1208575/2097152:ℚ), (-1431067/4194304:ℚ), (2022987/16777216:ℚ)]

private def mixed_111010 : ℚ := (996531/524288:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt37 pt32 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw14,pw13,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw188 := cornerPower qLo qHi (17999085/16777216:ℚ) (11178660027129,11178660027140) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (15555347/16777216:ℚ) (8870529132880,8870529132890) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (7166739/16777216:ℚ) (2597272605801,2597272605828) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw188,pw189,pw190,pw190]⟩

private def shift_111011 : Fin 3 → ℚ := ![(3873113/2097152:ℚ), (485059/524288:ℚ), (-6955815/8388608:ℚ)]

private def mixed_111011 : ℚ := (-697365/524288:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 2 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw162,pw121,pw39] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw191 := cornerPower qLo qHi (18489177/16777216:ℚ) (11664919523364,11664919523379) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (10870951/16777216:ℚ) (5027013827443,5027013827469) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (15065255/16777216:ℚ) (8431667070727,8431667070740) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw164,![pw191,pw192,pw193,pw192]⟩

private def shift_11110 : Fin 3 → ℚ := ![(5042571/4194304:ℚ), (4481727/4194304:ℚ), (-12896455/16777216:ℚ)]

private def mixed_11110 : ℚ := (-963335/1048576:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt40 pt34 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw71,pw183,pw151] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw194 := cornerPower qLo qHi (2523427/2097152:ℚ) (13408151628179,13408151628208) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (1670877/2097152:ℚ) (6975692006128,6975692006147) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw194,pw195,pw195,pw195]⟩

private def shift_11111 : Fin 3 → ℚ := ![(2592345/4194304:ℚ), (692099/2097152:ℚ), (-900967/4194304:ℚ)]

private def mixed_11111 : ℚ := (-146593/1048576:ℚ)

private def form_11111 : CornerBilinear := cornerBilinearOf 2 shift_11111 mixed_11111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111) (cross:=mixed_11111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111) (ps:=profiles) box_11111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw72,pw158,pw14] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (167/600:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (203/600:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(10548557/40000000:ℚ), (373318083/1000000000:ℚ), (45370999/125000000:ℚ)], ![(108216329/500000000:ℚ), (368910173/1000000000:ℚ), (414657169/1000000000:ℚ)], ![(132271109/500000000:ℚ), (13217929/40000000:ℚ), (405009557/1000000000:ℚ)], ![(27051429/125000000:ℚ), (353393501/1000000000:ℚ), (430195067/1000000000:ℚ)], ![(97121831/500000000:ℚ), (7792621/20000000:ℚ), (52015661/125000000:ℚ)], ![(39217943/200000000:ℚ), (1450337/3906250:ℚ), (432624013/1000000000:ℚ)]]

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


end HlawkaSeamLowStrip0000Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 9 → Fin 4 → ℚ := ![![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)]]
      let A : Fin 9 → Fin 3 → ℚ := ![![(33377373/125000000:ℚ), (368382639/1000000000:ℚ), (364598377/1000000000:ℚ)], ![(108955331/500000000:ℚ), (48567537/125000000:ℚ), (196774521/500000000:ℚ)], ![(3537009/20000000:ℚ), (415305303/1000000000:ℚ), (407844247/1000000000:ℚ)], ![(54446403/250000000:ℚ), (73843917/200000000:ℚ), (412994803/1000000000:ℚ)], ![(38697819/200000000:ℚ), (49289537/125000000:ℚ), (412194609/1000000000:ℚ)], ![(19636093/100000000:ℚ), (75214553/200000000:ℚ), (85513261/200000000:ℚ)], ![(88675259/500000000:ℚ), (20482277/50000000:ℚ), (206501971/500000000:ℚ)], ![(118549897/1000000000:ℚ), (443621807/1000000000:ℚ), (54728537/125000000:ℚ)], ![(119125469/1000000000:ℚ), (440450597/1000000000:ℚ), (220211967/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 9,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (167/600:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (203/600:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(10548557/40000000:ℚ), (373318083/1000000000:ℚ), (45370999/125000000:ℚ)], ![(108216329/500000000:ℚ), (368910173/1000000000:ℚ), (414657169/1000000000:ℚ)], ![(132271109/500000000:ℚ), (13217929/40000000:ℚ), (405009557/1000000000:ℚ)], ![(27051429/125000000:ℚ), (353393501/1000000000:ℚ), (430195067/1000000000:ℚ)], ![(97121831/500000000:ℚ), (7792621/20000000:ℚ), (52015661/125000000:ℚ)], ![(39217943/200000000:ℚ), (1450337/3906250:ℚ), (432624013/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip0001Chart0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip0000Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

