-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:10:39.123395+00:00
-- url     : https://prove2.me/submissions/fd9f6e05-cf3f-4b99-85b3-30d7fe53dbc2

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox100100Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (2711443/8388608:ℚ) (1669523976564,1669523976587) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5677165/8388608:ℚ) (5385875627200,5385875627226) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (11100051/8388608:ℚ) (15587879178828,15587879178878) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1869243/8388608:ℚ) (925904495685,925904495703) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2325061/8388608:ℚ) (1308491337405,1308491337426) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14452155/8388608:ℚ) (23682952131229,23682952131369) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (20565899/33554432:ℚ) (4602920739536,4602920739563) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (12988533/33554432:ℚ) (2221747194739,2221747194764) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3788683/33554432:ℚ) (315228772058,315228772068) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (37343115/33554432:ℚ) (11847818398517,11847818398534) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-1331519/8388608:ℚ), (1471139/16777216:ℚ), (-6754405/8388608:ℚ)]

private def mixed_000 : ℚ := (-1108575/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (16145991/33554432:ℚ) (3136757130401,3136757130429) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (631225/33554432:ℚ) (18409545726,18409545730) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (49700423/33554432:ℚ) (18638491450980,18638491451061) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (3826777/8388608:ℚ) (2882403926556,2882403926583) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4561831/8388608:ℚ) (3808000950066,3808000950094) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (12215385/8388608:ℚ) (18142337226913,18142337226989) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (5695845/8388608:ℚ) (5413990636367,5413990636393) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1501541/8388608:ℚ) (654321182723,654321182738) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2692763/8388608:ℚ) (1651330687410,1651330687433) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (9890149/8388608:ℚ) (12982111028498,12982111028524) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(1471983/4194304:ℚ), (57021/524288:ℚ), (-3370609/4194304:ℚ)]

private def mixed_0010 : ℚ := (1192747/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw31,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (19096905/33554432:ℚ) (4092813323436,4092813323464) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2319689/33554432:ℚ) (144855872871,144855872878) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6068919/33554432:ℚ) (665190052387,665190052402) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44262729/33554432:ℚ) (15511451417120,15511451417169) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (26084013/33554432:ℚ) (6708786327519,6708786327540) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7470419/33554432:ℚ) (924618651799,924618651817) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (918189/33554432:ℚ) (33342056412,33342056416) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (34472621/33554432:ℚ) (10437169946083,10437169946089) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-661905/2097152:ℚ), (-291425/2097152:ℚ), (-14824911/16777216:ℚ)]

private def mixed_00110 : ℚ := (-80225/65536:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (24285607/33554432:ℚ) (5990592697863,5990592697887) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (880217/33554432:ℚ) (31183184990,31183184994) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (41062823/33554432:ℚ) (13772078390650,13772078390683) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (13525283/16777216:ℚ) (7107051393668,7107051393688) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (942371/16777216:ℚ) (104233564496,104233564502) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3251933/16777216:ℚ) (742318193768,742318193784) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (17719587/16777216:ℚ) (10904782894553,10904782894563) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2350861/4194304:ℚ), (-36441/2097152:ℚ), (-1817567/2097152:ℚ)]

private def mixed_001110 : ℚ := (230379/262144:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw46,pw19,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw57 := cornerPower qLo qHi (25525453/33554432:ℚ) (6482519131731,6482519131753) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (359629/33554432:ℚ) (7547271955,7547271958) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (3834675/33554432:ℚ) (321315382957,321315382967) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (38108365/33554432:ℚ) (12234931731456,12234931731475) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (29369325/33554432:ℚ) (8096559768561,8096559768575) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (4185107/33554432:ℚ) (369084009538,369084009549) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (9197/33554432:ℚ) (22604722,22604725) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (33563629/33554432:ℚ) (10004344603018,10004344603021) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-18565/32768:ℚ), (-847517/2097152:ℚ), (-15877421/16777216:ℚ)]

private def mixed_0011110 : ℚ := (-1022733/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw43,pw66,pw68] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def pw69 := cornerPower qLo qHi (4054449/4194304:ℚ) (9476687787588,9476687787594) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (139855/4194304:ℚ) (45607793655,45607793660) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw69,pw70,pw70,pw69]⟩

private def gap6Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0011111 : Fin 3 → ℚ := ![(-969115/2097152:ℚ), (-595361/2097152:ℚ), (-1957297/2097152:ℚ)]

private def mixed_0011111 : ℚ := (-770577/262144:ℚ)

private def form_0011111 : CornerBilinear := cornerBilinearOf 2 shift_0011111 mixed_0011111

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111) (cross:=mixed_0011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111) (ps:=profiles) box_0011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw66,pw72,pw73] (by decide +kernel) (gx:=gap6Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw74 := cornerPower qLo qHi (16508137/33554432:ℚ) (3248997712803,3248997712831) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33823511/33554432:ℚ) (10127398762104,10127398762108) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33285353/33554432:ℚ) (9873197460187,9873197460191) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw74,pw75,pw74,pw76]⟩

private def pw77 := cornerPower qLo qHi (6586985/8388608:ℚ) (6816694401621,6816694401641) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (5995927/8388608:ℚ) (5872990122127,5872990122151) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (2392681/8388608:ℚ) (1369318095327,1369318095349) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw77,pw78,pw79,pw77]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-1331519/8388608:ℚ), (2486891/8388608:ℚ), (-6754405/8388608:ℚ)]

private def mixed_0100 : ℚ := (-29919/1048576:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt14 pt3 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw80,pw16,pw56] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw81 := cornerPower qLo qHi (11325925/16777216:ℚ) (5364535814926,5364535814951) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (22228507/16777216:ℚ) (15619502560726,15619502560776) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw81,pw82,pw81,pw81]⟩

private def pw83 := cornerPower qLo qHi (15959019/16777216:ℚ) (9238141141296,9238141141303) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (17595413/16777216:ℚ) (10783912158078,10783912158087) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (7570411/16777216:ℚ) (2832932754946,2832932754973) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw83,pw84,pw85,pw85]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-1012405/4194304:ℚ), (3392125/8388608:ℚ), (-3603511/4194304:ℚ)]

private def mixed_0101 : ℚ := (573615/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw56,pw18,pw86] (by decide +kernel) (gx:=gap0Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw87 := cornerPower qLo qHi (23243235/33554432:ℚ) (5588206802407,5588206802432) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (18699805/33554432:ℚ) (3958746675203,3958746675230) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (6466019/33554432:ℚ) (735483350212,735483350228) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (31631843/33554432:ℚ) (9107196550484,9107196550493) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (14356145/16777216:ℚ) (7811356758601,7811356758617) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (6615375/16777216:ℚ) (2287773115622,2287773115647) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1773233/16777216:ℚ) (283889521871,283889521880) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw91,pw92,pw93,pw91]⟩

private def gap9Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-661905/2097152:ℚ), (807543/2097152:ℚ), (-14824911/16777216:ℚ)]

private def mixed_011000 : ℚ := (49059/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt18 pt8 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw32,pw72,pw95] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw96 := cornerPower qLo qHi (31332073/33554432:ℚ) (8970782113066,8970782113075) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (18999575/33554432:ℚ) (4059800981660,4059800981688) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (6166249/33554432:ℚ) (682177495237,682177495253) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (22943465/33554432:ℚ) (5474407713698,5474407713723) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw96,pw97,pw98,pw99]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-1759673/4194304:ℚ), (2059443/4194304:ℚ), (-3817317/4194304:ℚ)]

private def mixed_011001 : ℚ := (242461/524288:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt15 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw101,pw102,pw71] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw103 := cornerPower qLo qHi (6803629/8388608:ℚ) (7175444457171,7175444457190) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2633555/8388608:ℚ) (1594153247504,1594153247526) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (512173/8388608:ℚ) (118965896198,118965896205) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7852205/8388608:ℚ) (9005634497902,9005634497911) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (15151809/16777216:ℚ) (8508575101032,8508575101044) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3722559/16777216:ℚ) (919660226816,919660226834) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (471745/16777216:ℚ) (34809934530,34809934534) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw107,pw108,pw109,pw107]⟩

private def gap11Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-18565/32768:ℚ), (1359069/2097152:ℚ), (-15877421/16777216:ℚ)]

private def mixed_01101000 : ℚ := (98105/131072:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt21 pt12 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw19,pw110,pw80] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw111 := cornerPower qLo qHi (7857981/8388608:ℚ) (9016136262538,9016136262547) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2627779/8388608:ℚ) (1588615220277,1588615220300) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (517949/8388608:ℚ) (121099333550,121099333557) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6809405/8388608:ℚ) (7185101900553,7185101900572) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw111,pw112,pw113,pw114]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101001 : Fin 3 → ℚ := ![(-680709/1048576:ℚ), (669157/1048576:ℚ), (-7928333/8388608:ℚ)]

private def mixed_01101001 : ℚ := (92367/65536:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw45,pw66,pw100] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw115 := cornerPower qLo qHi (1945683/2097152:ℚ) (8879674963697,8879674963707) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (151469/2097152:ℚ) (155264635910,155264635917) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (20397/2097152:ℚ) (6470750047,6470750050) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (2076755/2097152:ℚ) (9846284906559,9846284906563) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (31844485/33554432:ℚ) (9204422126259,9204422126268) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (5904251/33554432:ℚ) (636811569424,636811569439) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (387205/33554432:ℚ) (8484876094,8484876097) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (29747333/33554432:ℚ) (8262348680053,8262348680067) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw65,pw42,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw110.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-713027/1048576:ℚ), (1604331/2097152:ℚ), (-16115315/16777216:ℚ)]

private def mixed_011010100 : ℚ := (3449/2048:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw43,pw124,pw80] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw125 := cornerPower qLo qHi (31495777/33554432:ℚ) (9045183691165,9045183691174) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (4155807/33554432:ℚ) (364996919466,364996919477) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (38497/33554432:ℚ) (218624231,218624234) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw125,pw126,pw127,pw125]⟩

private def pw128 := cornerPower qLo qHi (7957875/8388608:ℚ) (9198474119653,9198474119661) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (430733/8388608:ℚ) (90410687964,90410687970) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (168589/8388608:ℚ) (20442757455,20442757459) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (8220019/8388608:ℚ) (9683341774606,9683341774611) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw123,pw3,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (32463291/33554432:ℚ) (9489517776268,9489517776274) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (3188293/33554432:ℚ) (239808482523,239808482532) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (42565/33554432:ℚ) (256355993,256355996) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (31414715/33554432:ℚ) (9008313600443,9008313600452) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw123,pw65,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw124.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-44071/131072:ℚ), (149843/1048576:ℚ), (-1969357/2097152:ℚ)]

private def mixed_01101010100 : ℚ := (-133471/16384:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw66,pw124,pw86] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw137 := cornerPower qLo qHi (32155211/33554432:ℚ) (9347178299145,9347178299152) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2447797/33554432:ℚ) (157738629674,157738629681) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (350645/33554432:ℚ) (7250633102,7250633105) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw123,pw123,![pw137,pw138,pw139,pw137]⟩

private def pw140 := cornerPower qLo qHi (32991487/33554432:ℚ) (9735397619850,9735397619855) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1611521/33554432:ℚ) (81321405561,81321405567) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (562945/33554432:ℚ) (15354707579,15354707582) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (31942911/33554432:ℚ) (9249554002384,9249554002392) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw123,![pw140,pw141,pw142,pw143]⟩

private def gap16Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_011010101010 : Fin 3 → ℚ := ![(-19951/131072:ℚ), (-31607/524288:ℚ), (-1957297/2097152:ℚ)]

private def mixed_011010101010 : ℚ := (-29023/2048:ℚ)

private def form_011010101010 : CornerBilinear := cornerBilinearOf 2 shift_011010101010 mixed_011010101010

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010) (cross:=mixed_011010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010) (ps:=profiles) box_011010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt13 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw144,pw110,pw86] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw145 := cornerPower qLo qHi (16648859/16777216:ℚ) (9879011325280,9879011325284) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1176933/16777216:ℚ) (148253087304,148253087311) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (128357/16777216:ℚ) (4423268719,4423268722) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (15600283/16777216:ℚ) (8911178132855,8911178132864) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw145,pw146,pw147,pw148]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw124.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(-313837/524288:ℚ), (218057/524288:ℚ), (-1988505/2097152:ℚ)]

private def mixed_011010101011 : ℚ := (1849/16384:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 2 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw66,pw124,pw71] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw149 := cornerPower qLo qHi (32670949/33554432:ℚ) (9585907405635,9585907405641) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (5077787/33554432:ℚ) (501431050824,501431050837) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (165093/33554432:ℚ) (2197216723,2197216726) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (29525221/33554432:ℚ) (8164783231845,8164783231859) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw123,pw42,![pw149,pw150,pw151,pw152]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw110.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-146069/131072:ℚ), (61373/65536:ℚ), (-16586981/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (70525/16384:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw46,pw124,pw71] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw153 := cornerPower qLo qHi (8224427/8388608:ℚ) (9691573315167,9691573315172) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (688469/8388608:ℚ) (190124893121,190124893129) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (33109/8388608:ℚ) (1549373621,1549373624) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (7831211/8388608:ℚ) (8967501846888,8967501846897) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw136,pw65,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (16553881/16777216:ℚ) (9789835897187,9789835897192) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2320487/16777216:ℚ) (434804588509,434804588522) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (38809/16777216:ℚ) (664317573,664317576) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (14718873/16777216:ℚ) (8126476262576,8126476262590) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw136,pw42,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw162 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw162.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw163 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011010101110 : Fin 3 → ℚ := ![(-169877/262144:ℚ), (418063/524288:ℚ), (-16342459/16777216:ℚ)]

private def mixed_011010101110 : ℚ := (-599/4096:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw163,pw124,pw100] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private def box_0110101011110 : RayRectangle := box_011010101111.half true false

private def box_01101010111100 : RayRectangle := box_0110101011110.half false false

private def pw164 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (16513499/16777216:ℚ) (9752011473441,9752011473445) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1836581/16777216:ℚ) (300131085456,300131085466) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1573/16777216:ℚ) (4128430,4128433) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (15202779/16777216:ℚ) (8553985243626,8553985243638) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw136,pw164,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (16550817/16777216:ℚ) (9786964059944,9786964059948) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1274975/16777216:ℚ) (168298823623,168298823631) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (95327/16777216:ℚ) (2760326226,2760326230) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (15633313/16777216:ℚ) (8941100709879,8941100709889) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw161,pw65,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (33268707/33554432:ℚ) (9865372718591,9865372718595) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3431453/33554432:ℚ) (269436403734,269436403743) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (23581/33554432:ℚ) (100534651,100534654) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (30385123/33554432:ℚ) (8544875130576,8544875130588) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw161,pw164,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw178 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw178.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw110.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010111100 : Fin 3 → ℚ := ![(339/16384:ℚ), (39929/65536:ℚ), (-2014829/2097152:ℚ)]

private def mixed_01101010111100 : ℚ := (-37783/4096:ℚ)

private def form_01101010111100 : CornerBilinear := cornerBilinearOf 2 shift_01101010111100 mixed_01101010111100

private theorem check_01101010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010111100) (cross:=mixed_01101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010111100) (ps:=profiles) box_01101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw66,pw124,pw100] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_01101010111101 : RayRectangle := box_0110101011110.half false true

private theorem check_01101010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111101 :=
  adaptiveCornerCheck_omitted (r:=box_01101010111101) (main:=2) ![⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8849465476287,8849465476298),
    (9440428223900,9440428223913),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011110 :=
  adaptiveCornerCheck_split box_0110101011110 false check_01101010111100 check_01101010111101

private def box_0110101011111 : RayRectangle := box_011010101111.half true true

private theorem check_0110101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011111 :=
  adaptiveCornerCheck_omitted (r:=box_0110101011111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_split box_011010101111 true check_0110101011110 check_0110101011111

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_split box_01101010111 false check_011010101110 check_011010101111

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw179 := cornerPower qLo qHi (4106837/4194304:ℚ) (9671497594928,9671497594934) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1136043/4194304:ℚ) (1261554548371,1261554548391) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (174677/4194304:ℚ) (64875309004,64875309009) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (3320405/4194304:ℚ) (6905190827762,6905190827782) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw65,pw15,![pw179,pw180,pw181,pw182]⟩

private def shift_011010110 : Fin 3 → ℚ := ![(-305193/524288:ℚ), (301259/524288:ℚ), (-3929005/4194304:ℚ)]

private def mixed_011010110 : ℚ := (118095/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt25 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw19,pw110,pw67] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted (r:=box_011010111) (main:=2) ![⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def pw183 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (30008883/33554432:ℚ) (8377785206513,8377785206526) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16128461/33554432:ℚ) (3131361040935,3131361040962) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (4843059/33554432:ℚ) (465192564151,465192564164) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (25814579/33554432:ℚ) (6599283586968,6599283586989) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw183,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (16326891/16777216:ℚ) (9577925287994,9577925287999) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6741781/16777216:ℚ) (2357445265829,2357445265855) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1646827/16777216:ℚ) (252489785376,252489785386) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (12132587/16777216:ℚ) (5982606040400,5982606040424) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw42,pw183,![pw188,pw189,pw190,pw191]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101100 : Fin 3 → ℚ := ![(-48247/131072:ℚ), (950029/2097152:ℚ), (-471253/524288:ℚ)]

private def mixed_01101100 : ℚ := (74735/262144:ℚ)

private def form_01101100 : CornerBilinear := cornerBilinearOf 2 shift_01101100 mixed_01101100

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100) (cross:=mixed_01101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100) (ps:=profiles) box_01101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt39 pt23 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw16,pw163,pw94] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw192 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (29125871/33554432:ℚ) (7990442263557,7990442263573) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (29594385/33554432:ℚ) (8195118508071,8195118508085) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (12348655/33554432:ℚ) (2050783706481,2050783706506) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (20737263/33554432:ℚ) (4663857630148,4663857630175) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw192,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (14405005/16777216:ℚ) (7853535438760,7853535438776) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (10760819/16777216:ℚ) (4946534473337,4946534473363) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (3919245/16777216:ℚ) (997857373767,997857373785) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (12307853/16777216:ℚ) (6120162540907,6120162540931) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw183,pw7,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (31553381/33554432:ℚ) (9071417955760,9071417955769) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (27166875/33554432:ℚ) (7155545717120,7155545717139) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (10581861/33554432:ℚ) (1605595229708,1605595229730) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (18970469/33554432:ℚ) (4049947999435,4049947999463) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw183,pw192,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw205.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(-217019/1048576:ℚ), (1554613/4194304:ℚ), (-7069811/8388608:ℚ)]

private def mixed_0111000 : ℚ := (135/2048:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw67,pw205,pw55] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw206 := cornerPower qLo qHi (19248571/33554432:ℚ) (4144451715032,4144451715060) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (22694469/33554432:ℚ) (5380542064424,5380542064450) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (44414395/33554432:ℚ) (15595776406377,15595776406426) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw206,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (26612821/33554432:ℚ) (6925630121175,6925630121195) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (9835605/33554432:ℚ) (1429868561100,1429868561122) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (15330219/33554432:ℚ) (2889304594392,2889304594419) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (35001429/33554432:ℚ) (10692067419802,10692067419810) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw214 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(476885/4194304:ℚ), (57021/524288:ℚ), (-3370609/4194304:ℚ)]

private def mixed_10000 : ℚ := (56011/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw213,pw18,pw214] (by decide +kernel) (gx:=gap9Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw215 := cornerPower qLo qHi (23202319/33554432:ℚ) (5572623326202,5572623326227) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (27129329/33554432:ℚ) (7139877841243,7139877841262) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (39979535/33554432:ℚ) (13200682456173,13200682456201) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw215,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (7730703/8388608:ℚ) (8785772135785,8785772135796) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (3536399/8388608:ℚ) (2543520081357,2543520081383) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4852209/8388608:ℚ) (4199277060331,4199277060359) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw218,pw219,pw220,pw218]⟩

private def shift_10001 : Fin 3 → ℚ := ![(-235965/2097152:ℚ), (1380601/8388608:ℚ), (-12533621/16777216:ℚ)]

private def mixed_10001 : ℚ := (-356243/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw101,pw55,pw56] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw221 := cornerPower qLo qHi (30934821/33554432:ℚ) (8791180626844,8791180626855) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (5768997/33554432:ℚ) (613845521852,613845521867) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (11008219/33554432:ℚ) (1709330784768,1709330784791) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw221,pw222,pw223,pw221]⟩

private def pw224 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(255235/4194304:ℚ), (-36441/2097152:ℚ), (-1817567/2097152:ℚ)]

private def mixed_100100 : ℚ := (-27407/524288:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw102,pw31,pw224] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw225 := cornerPower qLo qHi (29605575/33554432:ℚ) (8200030334603,8200030334617) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (245447/33554432:ℚ) (4119547470,4119547473) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (3948857/33554432:ℚ) (336611112387,336611112397) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33799879/33554432:ℚ) (10116186069238,10116186069242) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (28792001/33554432:ℚ) (7845755951520,7845755951536) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3626177/33554432:ℚ) (294069051473,294069051483) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (8956735/33554432:ℚ) (1232722280676,1232722280696) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (32986305/33554432:ℚ) (9732974090682,9732974090687) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (31283621/33554432:ℚ) (8948804761092,8948804761101) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1923493/33554432:ℚ) (107650636063,107650636069) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (6465115/33554432:ℚ) (735320381013,735320381028) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw233,pw234,pw235,pw233]⟩

private def pw236 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw237 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(482495/2097152:ℚ), (-457857/2097152:ℚ), (-1922921/2097152:ℚ)]

private def mixed_10010100 : ℚ := (63389/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw66,pw236,pw237] (by decide +kernel) (gx:=gap11Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw238 := cornerPower qLo qHi (31278643/33554432:ℚ) (8946547916326,8946547916336) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (178637/33554432:ℚ) (2489696347,2489696350) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (2275789/33554432:ℚ) (140534985929,140534985937) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (33375795/33554432:ℚ) (9915751292850,9915751292854) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (30274227/33554432:ℚ) (8495499174360,8495499174372) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (914099/33554432:ℚ) (33106965379,33106965384) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (5377357/33554432:ℚ) (549120806285,549120806299) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (32371379/33554432:ℚ) (9446969410727,9446969410734) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw65,pw42,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (7945523/8388608:ℚ) (9175854895553,9175854895561) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (81203/8388608:ℚ) (6422421042,6422421045) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (967373/8388608:ℚ) (325951598658,325951598669) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw246,pw247,pw248,pw246]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(355165/524288:ℚ), (-156123/262144:ℚ), (-16174495/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (165203/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw124,pw46,pw80] (by decide +kernel) (gx:=gap15Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw249 := cornerPower qLo qHi (983139/1048576:ℚ) (9029107880874,9029107880884) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (99/1048576:ℚ) (4174281,4174284) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (98205/1048576:ℚ) (234379411877,234379411886) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (1015907/1048576:ℚ) (9510715008356,9510715008362) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw123,pw65,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (33079503/33554432:ℚ) (9776595136932,9776595136936) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (474929/33554432:ℚ) (11727683442,11727683445) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1523505/33554432:ℚ) (74395100664,74395100670) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (32030927/33554432:ℚ) (9289981480157,9289981480165) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw123,pw3,![pw253,pw254,pw255,pw256]⟩

private def gap26Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(-119623/524288:ℚ), (-108373/1048576:ℚ), (-1957297/2097152:ℚ)]

private def mixed_10010101010 : ℚ := (-231053/16384:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt13 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw144,pw86] (by decide +kernel) (gx:=gap17Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw257 := cornerPower qLo qHi (32305231/33554432:ℚ) (9416391535318,9416391535325) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (200625/33554432:ℚ) (2992609843,2992609846) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (2297777/33554432:ℚ) (142693133203,142693133210) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw123,pw123,![pw257,pw258,pw259,pw257]⟩

private def pw260 := cornerPower qLo qHi (16275963/16777216:ℚ) (9530615936690,9530615936696) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (23035/16777216:ℚ) (290610714,290610717) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1549829/16777216:ℚ) (229328247199,229328247208) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (15751675/16777216:ℚ) (9048631018734,9048631018743) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw65,pw123,![pw260,pw261,pw262,pw263]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(176271/262144:ℚ), (-98861/131072:ℚ), (-4050263/4194304:ℚ)]

private def mixed_100101010110 : ℚ := (74949/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt54 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw66,pw86] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def pw264 := cornerPower qLo qHi (33437467/33554432:ℚ) (9944807279061,9944807279064) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (116965/33554432:ℚ) (1272469040,1272469043) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (2214117/33554432:ℚ) (134546866990,134546866997) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (31340315/33554432:ℚ) (8974522583202,8974522583212) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw264,pw265,pw266,pw267]⟩

private def shift_100101010111 : Fin 3 → ℚ := ![(41581/131072:ℚ), (-138715/524288:ℚ), (-15944323/16777216:ℚ)]

private def mixed_100101010111 : ℚ := (-111269/16384:ℚ)

private def form_100101010111 : CornerBilinear := cornerBilinearOf 2 shift_100101010111 mixed_100101010111

private theorem check_100101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111) (cross:=mixed_100101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111) (ps:=profiles) box_100101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw144,pw71] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw268 := cornerPower qLo qHi (16241109/16777216:ℚ) (9498288317977,9498288317983) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (512469/16777216:ℚ) (39691629003,39691629008) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (2633259/16777216:ℚ) (531289756630,531289756643) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (15192533/16777216:ℚ) (8544849724457,8544849724469) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw42,pw65,![pw268,pw269,pw270,pw271]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(328859/524288:ℚ), (-768557/1048576:ℚ), (-16121883/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (77317/16384:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt51 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw110,pw72,pw71] (by decide +kernel) (gx:=gap19Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw272 := cornerPower qLo qHi (33126207/33554432:ℚ) (9798481872564,9798481872568) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (620351/33554432:ℚ) (17909432669,17909432672) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (4622529/33554432:ℚ) (432068833365,432068833377) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (29980479/33554432:ℚ) (8365220347363,8365220347376) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw42,pw123,![pw272,pw273,pw274,pw275]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(150035/262144:ℚ), (-371391/524288:ℚ), (-4024027/4194304:ℚ)]

private def mixed_10010101110 : ℚ := (125845/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw46,pw71] (by decide +kernel) (gx:=gap19Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def pw276 := cornerPower qLo qHi (8255147/8388608:ℚ) (9749011775879,9749011775884) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (2389/8388608:ℚ) (24019117,24019120) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (657749/8388608:ℚ) (176855422382,176855422389) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (7861931/8388608:ℚ) (9023320644626,9023320644635) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw65,pw136,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (16400625/16777216:ℚ) (9646573250449,9646573250454) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (147697/16777216:ℚ) (5525227215,5525227218) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1949455/16777216:ℚ) (329887959593,329887959603) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (15352049/16777216:ℚ) (8687485086901,8687485086913) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw164,pw123,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (33175073/33554432:ℚ) (9821401109969,9821401109973) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (144929/33554432:ℚ) (1787336135,1787336138) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (3525087/33554432:ℚ) (281181869549,281181869559) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (30553633/33554432:ℚ) (8620105419134,8620105419146) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw164,pw136,![pw284,pw285,pw286,pw287]⟩

private def shift_1001010111100 : Fin 3 → ℚ := ![(232321/262144:ℚ), (-99049/65536:ℚ), (-8296371/8388608:ℚ)]

private def mixed_1001010111100 : ℚ := (94839/8192:ℚ)

private def form_1001010111100 : CornerBilinear := cornerBilinearOf 2 shift_1001010111100 mixed_1001010111100

private theorem check_1001010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111100) (cross:=mixed_1001010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111100) (ps:=profiles) box_1001010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw66,pw71] (by decide +kernel) (gx:=gap22Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private theorem check_1001010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111101) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9344872755736,9344872755750),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def box_10010101111100 : RayRectangle := box_1001010111110.half true false

private def pw288 := cornerPower qLo qHi (16619715/16777216:ℚ) (9851616111622,9851616111626) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (26429/16777216:ℚ) (361344974,361344977) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1206077/16777216:ℚ) (154113708375,154113708383) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (15702211/16777216:ℚ) (9003635928999,9003635929009) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw65,pw161,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (33374225/33554432:ℚ) (9915012016736,9915012016739) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (81937/33554432:ℚ) (723852823,723852826) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (3325935/33554432:ℚ) (256423232352,256423232362) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (30490641/33554432:ℚ) (8591954532816,8591954532828) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw164,pw161,![pw292,pw293,pw294,pw295]⟩

private def shift_10010101111100 : Fin 3 → ℚ := ![(409183/524288:ℚ), (-63575/65536:ℚ), (-8225423/8388608:ℚ)]

private def mixed_10010101111100 : ℚ := (9845/2048:ℚ)

private def form_10010101111100 : CornerBilinear := cornerBilinearOf 2 shift_10010101111100 mixed_10010101111100

private theorem check_10010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111100) (cross:=mixed_10010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111100) (ps:=profiles) box_10010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw66,pw100] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10010101111101 : RayRectangle := box_1001010111110.half true true

private theorem check_10010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111101 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111101) (main:=2) ![⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8849465476287,8849465476298),
    (9440428223900,9440428223913),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_split box_1001010111110 true check_10010101111100 check_10010101111101

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111111) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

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

private def pw296 := cornerPower qLo qHi (8256815/8388608:ℚ) (9752134089229,9752134089233) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (916783/8388608:ℚ) (299350539323,299350539333) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (2228945/8388608:ℚ) (1223800328976,1223800328996) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (7208239/8388608:ℚ) (7863451722050,7863451722066) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw296,pw297,pw298,pw299]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(376347/1048576:ℚ), (-793649/2097152:ℚ), (-15653567/16777216:ℚ)]

private def mixed_10010110 : ℚ := (399181/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt48 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw46,pw19,pw86] (by decide +kernel) (gx:=gap12Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw300 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (16070757/16777216:ℚ) (9340868442440,9340868442447) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1390693/16777216:ℚ) (193143937482,193143937490) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (3852187/16777216:ℚ) (970932626624,970932626642) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15022181/16777216:ℚ) (8393489553408,8393489553421) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw300,pw42,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (16640049/16777216:ℚ) (9870727008798,9870727008802) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (911409/16777216:ℚ) (98858041576,98858041582) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (3282895/16777216:ℚ) (753551371981,753551371997) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (14542897/16777216:ℚ) (7973022941811,7973022941826) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw300,pw65,![pw305,pw306,pw307,pw308]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw66.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(310709/1048576:ℚ), (-270047/1048576:ℚ), (-15427865/16777216:ℚ)]

private def mixed_1001011100 : ℚ := (60013/65536:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt60 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw144,pw43,pw100] (by decide +kernel) (gx:=gap27Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private def box_10010111010 : RayRectangle := box_1001011101.half true false

private theorem check_10010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111010 :=
  adaptiveCornerCheck_omitted (r:=box_10010111010) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10010111011 : RayRectangle := box_1001011101.half true true

private theorem check_10010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111011 :=
  adaptiveCornerCheck_omitted (r:=box_10010111011) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_split box_1001011101 true check_10010111010 check_10010111011

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private theorem check_1001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_omitted (r:=box_1001011110) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8655380965571,8655380965596),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private theorem check_1001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_omitted (r:=box_1001011111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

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

private def pw309 := cornerPower qLo qHi (14483863/16777216:ℚ) (7921786723586,7921786723602) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (6095255/16777216:ℚ) (2009312950000,2009312950024) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (8584809/16777216:ℚ) (3457744798838,3457744798865) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (16581015/16777216:ℚ) (9815281720409,9815281720413) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw183,pw7,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (32821105/33554432:ℚ) (9655829785083,9655829785088) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (7655281/33554432:ℚ) (961144954164,961144954182) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (13316239/33554432:ℚ) (2311246567370,2311246567396) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (28626801/33554432:ℚ) (7774526111756,7774526111773) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw183,pw15,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1001100 : Fin 3 → ℚ := ![(679489/2097152:ℚ), (-532469/2097152:ℚ), (-15644279/16777216:ℚ)]

private def mixed_1001100 : ℚ := (468621/524288:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw205,pw317,pw237] (by decide +kernel) (gx:=gap23Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw318 := cornerPower qLo qHi (15432877/16777216:ℚ) (8760091723686,8760091723696) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (4947117/16777216:ℚ) (1443401197272,1443401197293) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (7635795/16777216:ℚ) (2871810553787,2871810553814) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw183,pw183,![pw318,pw319,pw320,pw318]⟩

private def pw321 := cornerPower qLo qHi (32802141/33554432:ℚ) (9646988570423,9646988570428) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (11830621/33554432:ℚ) (1916109627415,1916109627440) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (17529507/33554432:ℚ) (3573320523834,3573320523862) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (28607837/33554432:ℚ) (7766364688849,7766364688865) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw7,pw183,![pw321,pw322,pw323,pw324]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw205.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw325 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10011010 : Fin 3 → ℚ := ![(108431/1048576:ℚ), (143027/2097152:ℚ), (-1767719/2097152:ℚ)]

private def mixed_10011010 : ℚ := (18699/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt47 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw325,pw213,pw86] (by decide +kernel) (gx:=gap28Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw326 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (31835429/33554432:ℚ) (9200273717168,9200273717176) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (8766757/33554432:ℚ) (1191538408431,1191538408452) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (14301915/33554432:ℚ) (2588213541726,2588213541753) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (29738277/33554432:ℚ) (8258362359526,8258362359540) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw183,pw326,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (31832717/33554432:ℚ) (9199031527544,9199031527552) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (10861197/33554432:ℚ) (1673288906816,1673288906839) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (16401779/33554432:ℚ) (3215883029089,3215883029117) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (29735565/33554432:ℚ) (8257168714412,8257168714425) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw331,pw183,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower qLo qHi (16397847/16777216:ℚ) (9643983592623,9643983592628) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (4863511/16777216:ℚ) (1404930129707,1404930129728) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (7719401/16777216:ℚ) (2921807612137,2921807612165) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (14300695/16777216:ℚ) (7763590852776,7763590852792) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw331,pw326,![pw336,pw337,pw338,pw339]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw205.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw102.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(121801/1048576:ℚ), (38713/1048576:ℚ), (-7172969/8388608:ℚ)]

private def mixed_1001101100 : ℚ := (3349/32768:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw19,pw16,pw100] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private def box_10011011010 : RayRectangle := box_1001101101.half false false

private def pw340 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (32315109/33554432:ℚ) (9420955460406,9420955460413) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (9246437/33554432:ℚ) (1296512955132,1296512955153) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (14870811/33554432:ℚ) (2753278232521,2753278232548) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (29169381/33554432:ℚ) (8009369606232,8009369606247) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw340,pw326,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (16648249/16777216:ℚ) (9878437640695,9878437640699) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (4065337/16777216:ℚ) (1057450596117,1057450596136) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (6944711/16777216:ℚ) (2470900180060,2470900180086) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (14026809/16777216:ℚ) (7529249885383,7529249885401) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw340,pw15,![pw345,pw346,pw347,pw348]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw205.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011010 : Fin 3 → ℚ := ![(66043/524288:ℚ), (179/16384:ℚ), (-14487653/16777216:ℚ)]

private def mixed_10011011010 : ℚ := (4287/32768:ℚ)

private def form_10011011010 : CornerBilinear := cornerBilinearOf 2 shift_10011011010 mixed_10011011010

private theorem check_10011011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011010) (cross:=mixed_10011011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011010) (ps:=profiles) box_10011011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt71 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw236,pw31,pw67] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_10011011011 : RayRectangle := box_1001101101.half false true

private theorem check_10011011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011011 :=
  adaptiveCornerCheck_omitted (r:=box_10011011011) (main:=2) ![⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_split box_1001101101 false check_10011011010 check_10011011011

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def box_10011011100 : RayRectangle := box_1001101110.half false false

private def pw349 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (32317147/33554432:ℚ) (9421897177616,9421897177623) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (11345627/33554432:ℚ) (1793111335294,1793111335318) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (16965925/33554432:ℚ) (3392953700732,3392953700760) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (29171419/33554432:ℚ) (8010256564463,8010256564478) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw349,pw183,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (2079819/2097152:ℚ) (9869319588195,9869319588199) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (638027/2097152:ℚ) (1516721628451,1516721628473) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (1000373/2097152:ℚ) (3093751011971,3093751011998) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (1752139/2097152:ℚ) (7521001643580,7521001643598) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw349,pw326,![pw354,pw355,pw356,pw357]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw325.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw325 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011100 : Fin 3 → ℚ := ![(28989/262144:ℚ), (43319/1048576:ℚ), (-14305023/16777216:ℚ)]

private def mixed_10011011100 : ℚ := (755/8192:ℚ)

private def form_10011011100 : CornerBilinear := cornerBilinearOf 2 shift_10011011100 mixed_10011011100

private theorem check_10011011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011100) (cross:=mixed_10011011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011100) (ps:=profiles) box_10011011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw19,pw317,pw67] (by decide +kernel) (gx:=gap33Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10011011101 : RayRectangle := box_1001101110.half false true

private theorem check_10011011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011011101) (main:=2) ![⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_split box_1001101110 false check_10011011100 check_10011011101

private def box_1001101111 : RayRectangle := box_100110111.half true true

private theorem check_1001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101111 :=
  adaptiveCornerCheck_omitted (r:=box_1001101111) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw358 := cornerPower qLo qHi (31966089/33554432:ℚ) (9260193800821,9260193800829) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (4703113/33554432:ℚ) (444067820228,444067820241) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (9976951/33554432:ℚ) (1462573666980,1462573667001) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (29868937/33554432:ℚ) (8315945742756,8315945742769) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw300,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (7968637/8388608:ℚ) (9218198454791,9218198454799) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1677181/8388608:ℚ) (779716849499,779716849516) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (3041411/8388608:ℚ) (2002820757642,2002820757666) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (7444349/8388608:ℚ) (8275587068677,8275587068690) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw326,pw15,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (32890791/33554432:ℚ) (9688343789786,9688343789791) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (5627815/33554432:ℚ) (590206655078,590206655092) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (11149401/33554432:ℚ) (1744207096307,1744207096331) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (28696487/33554432:ℚ) (7804543619596,7804543619612) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw326,pw300,![pw366,pw367,pw368,pw369]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw46.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(168949/1048576:ℚ), (-5349/131072:ℚ), (-14764169/16777216:ℚ)]

private def mixed_1001110000 : ℚ := (15025/65536:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw72,pw205,pw100] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private def box_10011100010 : RayRectangle := box_1001110001.half true false

private def pw370 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (505935/524288:ℚ) (9450883269883,9450883269890) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (96335/524288:ℚ) (682035645944,682035645959) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (182193/524288:ℚ) (1872585335795,1872585335820) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (456783/524288:ℚ) (8037558896026,8037558896041) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw326,pw370,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (16660315/16777216:ℚ) (9889787593474,9889787593478) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (3553115/16777216:ℚ) (854200708221,854200708238) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (6408357/16777216:ℚ) (2175345052534,2175345052559) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (14038875/16777216:ℚ) (7539517850389,7539517850406) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw183,pw370,![pw375,pw376,pw377,pw378]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw102.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw72.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100010 : Fin 3 → ℚ := ![(148155/1048576:ℚ), (-9839/524288:ℚ), (-14637563/16777216:ℚ)]

private def mixed_10011100010 : ℚ := (5767/32768:ℚ)

private def form_10011100010 : CornerBilinear := cornerBilinearOf 2 shift_10011100010 mixed_10011100010

private theorem check_10011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100010) (cross:=mixed_10011100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100010) (ps:=profiles) box_10011100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt71 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw43,pw45,pw67] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_10011100011 : RayRectangle := box_1001110001.half true true

private theorem check_10011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100011 :=
  adaptiveCornerCheck_omitted (r:=box_10011100011) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_split box_1001110001 true check_10011100010 check_10011100011

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private def box_1001110010 : RayRectangle := box_100111001.half false false

private def box_10011100100 : RayRectangle := box_1001110010.half true false

private def pw379 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (32492491/33554432:ℚ) (9503049953183,9503049953189) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (4180939/33554432:ℚ) (368501586123,368501586135) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (9450549/33554432:ℚ) (1342166710753,1342166710775) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (29346763/33554432:ℚ) (8086703658491,8086703658506) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw379,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (4175993/4194304:ℚ) (9930893974311,9930893974314) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (637049/4194304:ℚ) (504346129884,504346129897) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1329031/4194304:ℚ) (1617729552101,1617729552124) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3520633/4194304:ℚ) (7576712357160,7576712357177) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw326,pw379,![pw384,pw385,pw386,pw387]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw163.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100100 : Fin 3 → ℚ := ![(22421/131072:ℚ), (-19555/262144:ℚ), (-14870453/16777216:ℚ)]

private def mixed_10011100100 : ℚ := (9249/32768:ℚ)

private def form_10011100100 : CornerBilinear := cornerBilinearOf 2 shift_10011100100 mixed_10011100100

private theorem check_10011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100100) (cross:=mixed_10011100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100100) (ps:=profiles) box_10011100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt86 pt83 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw46,pw19,pw67] (by decide +kernel) (gx:=gap34Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_10011100101 : RayRectangle := box_1001110010.half true true

private theorem check_10011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100101 :=
  adaptiveCornerCheck_omitted (r:=box_10011100101) (main:=2) ![⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_split box_1001110010 true check_10011100100 check_10011100101

private def box_1001110011 : RayRectangle := box_100111001.half false true

private theorem check_1001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110011 :=
  adaptiveCornerCheck_omitted (r:=box_1001110011) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_split box_100111001 false check_1001110010 check_1001110011

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw388 := cornerPower qLo qHi (13620955/16777216:ℚ) (7186895642914,7186895642933) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (9426651/16777216:ℚ) (4010374015948,4010374015975) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (11544869/16777216:ℚ) (5529828112258,5529828112283) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (17815259/16777216:ℚ) (10998248548002,10998248548013) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw7,pw192,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (18060573/16777216:ℚ) (11239247409612,11239247409624) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw192,pw0,![pw392,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (31234863/33554432:ℚ) (8926708701701,8926708701711) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (22846255/33554432:ℚ) (5437690541352,5437690541377) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (27485393/33554432:ℚ) (7288971691702,7288971691720) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw192,pw192,![pw395,pw396,pw397,pw395]⟩

private def pw398 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw398.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw398 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw399 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw400 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(1813149/4194304:ℚ), (-919819/4194304:ℚ), (-17821157/16777216:ℚ)]

private def mixed_101000 : ℚ := (268633/524288:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw399,pw100,pw400] (by decide +kernel) (gx:=gap25Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw401 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (29257941/33554432:ℚ) (8047945237197,8047945237212) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (20869333/33554432:ℚ) (4711023139724,4711023139751) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (25268011/33554432:ℚ) (6379199242222,6379199242244) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (33452245/33554432:ℚ) (9951774407009,9951774407013) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw401,pw192,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (1027577/1048576:ℚ) (9684456466870,9684456466875) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (503289/1048576:ℚ) (3124220886835,3124220886863) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (676359/1048576:ℚ) (4990996398010,4990996398037) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (896505/1048576:ℚ) (7800954487253,7800954487269) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw401,pw7,![pw406,pw407,pw408,pw409]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(125129/1048576:ℚ), (143943/2097152:ℚ), (-882489/1048576:ℚ)]

private def mixed_1010010 : ℚ := (56379/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt47 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw17,pw44,pw237] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw410 := cornerPower qLo qHi (31054093/33554432:ℚ) (8844963785104,8844963785115) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (18471181/33554432:ℚ) (3882309781604,3882309781632) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (23471859/33554432:ℚ) (5675576863861,5675576863886) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw401,pw401,![pw410,pw411,pw412,pw410]⟩

private def pw413 := cornerPower qLo qHi (33025571/33554432:ℚ) (9751343648584,9751343648588) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (20442659/33554432:ℚ) (4559279809269,4559279809296) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (25694685/33554432:ℚ) (6550770662536,6550770662558) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (28831267/33554432:ℚ) (7862721650785,7862721650801) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw192,pw401,![pw413,pw414,pw415,pw416]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw17.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw17.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(76447/1048576:ℚ), (68445/524288:ℚ), (-13536347/16777216:ℚ)]

private def mixed_10100110 : ℚ := (1361/65536:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt93 pt90 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw18,pw399,pw86] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw417 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (15982019/16777216:ℚ) (9259252112741,9259252112749) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (8641987/16777216:ℚ) (3494317300835,3494317300863) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (11280957/16777216:ℚ) (5330816702551,5330816702577) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (14933443/16777216:ℚ) (8315040702682,8315040702695) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw401,pw417,![pw418,pw419,pw420,pw421]⟩

private def pw422 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (32039643/33554432:ℚ) (9293988450384,9293988450391) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (19456731/33554432:ℚ) (4215713109879,4215713109906) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (24583461/33554432:ℚ) (6107460731877,6107460731900) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (29942491/33554432:ℚ) (8348426769551,8348426769564) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw422,pw401,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (32947613/33554432:ℚ) (9714885571136,9714885571140) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (18267549/33554432:ℚ) (3814692799056,3814692799084) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (23675491/33554432:ℚ) (5753816500978,5753816501003) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (28753309/33554432:ℚ) (7829051494931,7829051494947) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw422,pw417,![pw427,pw428,pw429,pw430]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw17.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw32.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(10347/131072:ℚ), (118881/1048576:ℚ), (-13718327/16777216:ℚ)]

private def mixed_1010011100 : ℚ := (1975/65536:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw213,pw398,pw100] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011101) (main:=2) ![⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private def box_1010011110 : RayRectangle := box_101001111.half true false

private theorem check_1010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110 :=
  adaptiveCornerCheck_omitted (r:=box_1010011110) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1010011111 : RayRectangle := box_101001111.half true true

private theorem check_1010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011111 :=
  adaptiveCornerCheck_omitted (r:=box_1010011111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_split box_101001111 true check_1010011110 check_1010011111

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw431 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (14856717/16777216:ℚ) (8247430475276,8247430475289) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (16600563/16777216:ℚ) (9833628619872,9833628619876) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (16953869/16777216:ℚ) (10167399281901,10167399281906) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw431,pw0,![pw432,pw432,pw433,pw434]⟩

private def pw435 := cornerPower qLo qHi (16606169/16777216:ℚ) (9838892499649,9838892499653) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (12411865/16777216:ℚ) (6202340239797,6202340239820) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (14851111/16777216:ℚ) (8242498510551,8242498510565) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (14509017/16777216:ℚ) (7943603233535,7943603233551) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw431,pw192,![pw435,pw436,pw437,pw438]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw398.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw398 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw439 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_1010100 : Fin 3 → ℚ := ![(32485/524288:ℚ), (671453/4194304:ℚ), (-6580675/8388608:ℚ)]

private def mixed_1010100 : ℚ := (3421/524288:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw67,pw86,pw439] (by decide +kernel) (gx:=gap46Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw440 := cornerPower qLo qHi (31451179/33554432:ℚ) (9024891941220,9024891941230) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (27256875/33554432:ℚ) (7193154128628,7193154128647) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (31463381/33554432:ℚ) (9030442086709,9030442086718) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw431,pw431,![pw440,pw441,pw442,pw440]⟩

private def pw443 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw443,pw443,pw444,pw443]⟩

private def pw445 := cornerPower qLo qHi (33431357/33554432:ℚ) (9941927229307,9941927229311) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (29237053/33554432:ℚ) (8038840521279,8038840521294) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (33677507/33554432:ℚ) (10058197505367,10058197505370) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw0,pw431,![pw445,pw446,pw447,pw446]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw94.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw94.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(7625/131072:ℚ), (354381/2097152:ℚ), (-6506057/8388608:ℚ)]

private def mixed_10101010 : ℚ := (359/131072:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw71,pw237,pw80] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw448 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (8082187/8388608:ℚ) (9427258418963,9427258418969) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (6509323/8388608:ℚ) (6689750444079,6689750444100) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (7646453/8388608:ℚ) (8634499203585,8634499203597) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (7557899/8388608:ℚ) (8476546023912,8476546023924) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw431,pw448,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (4055157/4194304:ℚ) (9479310792841,9479310792847) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (3530869/4194304:ℚ) (7611656815959,7611656815976) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (4071307/4194304:ℚ) (9539216184899,9539216184905) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (3793013/4194304:ℚ) (8526599295141,8526599295153) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw453,pw431,![pw454,pw455,pw456,pw457]⟩

private def pw458 := cornerPower qLo qHi (33318347/33554432:ℚ) (9888713628890,9888713628894) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (27026891/33554432:ℚ) (7097195162549,7097195162568) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (31693365/33554432:ℚ) (9135286862640,9135286862649) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (29124043/33554432:ℚ) (7989647424670,7989647424685) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw453,pw448,![pw458,pw459,pw460,pw461]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw94.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(65191/1048576:ℚ), (164315/1048576:ℚ), (-13192539/16777216:ℚ)]

private def mixed_1010101100 : ℚ := (239/32768:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw399,pw86,pw100] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101101) (main:=2) ![⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pw462 := cornerPower qLo qHi (16063359/16777216:ℚ) (9334054071694,9334054071701) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (10820479/16777216:ℚ) (4990071732479,4990071732505) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (13296769/16777216:ℚ) (6917678239364,6917678239384) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (15014783/16777216:ℚ) (8386938964910,8386938964923) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw192,pw422,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (32223539/33554432:ℚ) (9378678738938,9378678738946) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (23834931/33554432:ℚ) (5815352191398,5815352191422) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (28593869/33554432:ℚ) (7760355388004,7760355388020) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (30126387/33554432:ℚ) (8429838457271,8429838457284) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw448,pw192,![pw466,pw467,pw468,pw469]⟩

private def pw470 := cornerPower qLo qHi (33114333/33554432:ℚ) (9792915688257,9792915688261) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (22628573/33554432:ℚ) (5355801197186,5355801197211) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (27703075/33554432:ℚ) (7380680188366,7380680188385) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (28920029/33554432:ℚ) (7901122954080,7901122954095) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw448,pw422,![pw470,pw471,pw472,pw473]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw398.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw398 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw18.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(9079/131072:ℚ), (143989/1048576:ℚ), (-13448579/16777216:ℚ)]

private def mixed_1010110000 : ℚ := (1061/65536:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw101,pw94,pw100] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def pw474 := cornerPower qLo qHi (31856983/33554432:ℚ) (9210148394089,9210148394097) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (12982615/33554432:ℚ) (2220142950060,2220142950085) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (18474665/33554432:ℚ) (3883470472606,3883470472634) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (29759831/33554432:ℚ) (8267851285280,8267851285294) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw7,pw331,![pw474,pw475,pw476,pw477]⟩

private def pw478 := cornerPower qLo qHi (31902149/33554432:ℚ) (9230853269562,9230853269570) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (15124933/33554432:ℚ) (2828222233027,2828222233054) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (20526651/33554432:ℚ) (4589005849531,4589005849558) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (29804997/33554432:ℚ) (8287748189755,8287748189768) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw417,pw7,![pw478,pw479,pw480,pw481]⟩

private def pw482 := cornerPower qLo qHi (8208193/8388608:ℚ) (9661270547236,9661270547241) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (3489601/8388608:ℚ) (2490378691854,2490378691881) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (4899007/8388608:ℚ) (4263649958460,4263649958488) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (7159617/8388608:ℚ) (7779548740293,7779548740309) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw417,pw331,![pw482,pw483,pw484,pw485]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw325.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw325 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(97623/1048576:ℚ), (86021/1048576:ℚ), (-3502835/4194304:ℚ)]

private def mixed_1011000000 : ℚ := (887/16384:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt109 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw31,pw17,pw100] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private def box_10110000010 : RayRectangle := box_1011000001.half false false

private def pw486 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (16172349/16777216:ℚ) (9434631327823,9434631327830) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (6735165/16777216:ℚ) (2353779567028,2353779567053) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (9517763/16777216:ℚ) (4071983330971,4071983330998) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (14599485/16777216:ℚ) (8022250595393,8022250595408) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw486,pw331,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (33287655/33554432:ℚ) (9874279735497,9874279735501) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (12316135/33554432:ℚ) (2042230381657,2042230381682) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (18092569/33554432:ℚ) (3756940850384,3756940850412) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (28044775/33554432:ℚ) (7525488555668,7525488555685) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw486,pw183,![pw491,pw492,pw493,pw494]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw205.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000010 : Fin 3 → ℚ := ![(12995/131072:ℚ), (34101/524288:ℚ), (-14138945/16777216:ℚ)]

private def mixed_10110000010 : ℚ := (2201/32768:ℚ)

private def form_10110000010 : CornerBilinear := cornerBilinearOf 2 shift_10110000010 mixed_10110000010

private theorem check_10110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000010) (cross:=mixed_10110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000010) (ps:=profiles) box_10110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt73 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw45,pw213,pw67] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_10110000011 : RayRectangle := box_1011000001.half false true

private theorem check_10110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000011 :=
  adaptiveCornerCheck_omitted (r:=box_10110000011) (main:=2) ![⟨(3842044763828,3842044763856),
    (6907329645557,6907329645606),
    (7142184228789,7142184228836)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_split box_1011000001 false check_10110000010 check_10110000011

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private theorem check_1011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010 :=
  adaptiveCornerCheck_omitted (r:=box_1011000010) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1011000011 : RayRectangle := box_101100001.half true true

private theorem check_1011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000011 :=
  adaptiveCornerCheck_omitted (r:=box_1011000011) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_split box_101100001 true check_1011000010 check_1011000011

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private def box_101110 : RayRectangle := box_10111.half true false

private theorem check_101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_omitted (r:=box_101110) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private theorem check_101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_omitted (r:=box_101111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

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

private def pw495 := cornerPower qLo qHi (16345707/16777216:ℚ) (9595426196237,9595426196243) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (693653/16777216:ℚ) (64132968780,64132968785) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (431509/16777216:ℚ) (30222995325,30222995329) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (16083563/16777216:ℚ) (9352668513038,9352668513045) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw3,pw136,![pw495,pw496,pw497,pw498]⟩

private def pw499 := cornerPower qLo qHi (32701209/33554432:ℚ) (9599983332883,9599983332889) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (853223/33554432:ℚ) (29681125796,29681125800) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (1377511/33554432:ℚ) (63416769525,63416769530) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (32176921/33554432:ℚ) (9357182760776,9357182760783) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw136,pw3,![pw499,pw500,pw501,pw502]⟩

private def pw503 := cornerPower qLo qHi (33091961/33554432:ℚ) (9782431520226,9782431520230) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (986759/33554432:ℚ) (37373901860,37373901865) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (32043385/33554432:ℚ) (9295708940055,9295708940062) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw136,pw136,![pw503,pw504,pw504,pw505]⟩

private def gap57Cap : ℚ := 4*(pw161.cert.values.hi)

private theorem gap57 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_uniform pw161 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000 : Fin 3 → ℚ := ![(-3473/262144:ℚ), (3161/131072:ℚ), (-1957297/2097152:ℚ)]

private def mixed_11000000000000 : ℚ := (-67465/2048:ℚ)

private def form_11000000000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000 mixed_11000000000000

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000) (cross:=mixed_11000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000) (ps:=profiles) box_11000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw110,pw71] (by decide +kernel) (gx:=gap57Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pw506 := cornerPower qLo qHi (33309669/33554432:ℚ) (9884631733185,9884631733188) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (1293339/33554432:ℚ) (57385683604,57385683609) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (769051/33554432:ℚ) (25176004743,25176004747) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (31736805/33554432:ℚ) (9155140344319,9155140344328) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw136,pw123,![pw506,pw507,pw508,pw509]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw162.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001 : Fin 3 → ℚ := ![(-6899/8192:ℚ), (-37929/262144:ℚ), (-15614125/16777216:ℚ)]

private def mixed_11000000000001 : ℚ := (82365/4096:ℚ)

private def form_11000000000001 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001 mixed_11000000000001

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001) (cross:=mixed_11000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001) (ps:=profiles) box_11000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt30 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw124,pw71] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def pw510 := cornerPower qLo qHi (33355645/33554432:ℚ) (9906264676291,9906264676295) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (723075/33554432:ℚ) (22832555430,22832555434) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (1247363/33554432:ℚ) (54186202538,54186202543) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (31782781/33554432:ℚ) (9176170181798,9176170181806) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw123,pw136,![pw510,pw511,pw512,pw513]⟩

private def shift_11000000000010 : Fin 3 → ℚ := ![(-58075/131072:ℚ), (-121609/131072:ℚ), (-15545699/16777216:ℚ)]

private def mixed_11000000000010 : ℚ := (57305/2048:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt116 pt56 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap58Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def box_110000000000110 : RayRectangle := box_11000000000011.half false false

private def pw514 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (16613689/16777216:ℚ) (9845955205326,9845955205330) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (425671/16777216:ℚ) (29577481503,29577481507) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (556743/16777216:ℚ) (45262363886,45262363890) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (15958329/16777216:ℚ) (9237508086954,9237508086962) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw514,pw136,![pw515,pw516,pw517,pw518]⟩

private def pw519 := cornerPower qLo qHi (33458739/33554432:ℚ) (9954836590332,9954836590335) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (1144269/33554432:ℚ) (47261612101,47261612106) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (882125/33554432:ℚ) (31290387080,31290387084) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (31623731/33554432:ℚ) (9103495077626,9103495077635) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw514,pw123,![pw519,pw520,pw521,pw522]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw162.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110 : Fin 3 → ℚ := ![(2327/32768:ℚ), (35871/131072:ℚ), (-15853509/16777216:ℚ)]

private def mixed_110000000000110 : ℚ := (-13653/2048:ℚ)

private def form_110000000000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110 mixed_110000000000110

private theorem check_110000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110) (cross:=mixed_110000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110) (ps:=profiles) box_110000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt117 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw110,pw71] (by decide +kernel) (gx:=gap59Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_110000000000111 : RayRectangle := box_11000000000011.half false true

private def box_1100000000001110 : RayRectangle := box_110000000000111.half true false

private def pw523 := cornerPower qLo qHi (16673257/16777216:ℚ) (9901966906552,9901966906555) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (497175/16777216:ℚ) (37830622213,37830622217) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (15886825/16777216:ℚ) (9171992162877,9171992162885) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw514,pw514,![pw523,pw524,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (33481959/33554432:ℚ) (9965788602266,9965788602269) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (858905/33554432:ℚ) (29995019310,29995019314) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (1121049/33554432:ℚ) (45750596361,45750596365) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (31646951/33554432:ℚ) (9114091750065,9114091750074) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw123,pw514,![pw526,pw527,pw528,pw529]⟩

private def pw530 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw530.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw530 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110 : Fin 3 → ℚ := ![(17161/131072:ℚ), (16735/65536:ℚ), (-15870157/16777216:ℚ)]

private def mixed_1100000000001110 : ℚ := (-3589/512:ℚ)

private def form_1100000000001110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110 mixed_1100000000001110

private theorem check_1100000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110) (cross:=mixed_1100000000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110) (ps:=profiles) box_1100000000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt121 pt118 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap60Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1100000000001111 : RayRectangle := box_110000000000111.half true true

private def box_11000000000011110 : RayRectangle := box_1100000000001111.half false false

private def pw531 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (16707555/16777216:ℚ) (9934270434522,9934270434526) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (462877/16777216:ℚ) (33778504226,33778504231) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (528413/16777216:ℚ) (41666619498,41666619503) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (15855587/16777216:ℚ) (9143424226344,9143424226352) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw531,pw514,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (261959/262144:ℚ) (9988816927576,9988816927579) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (8377/262144:ℚ) (42634934392,42634934397) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (7353/262144:ℚ) (34675183056,34675183060) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (246599/262144:ℚ) (9076563438474,9076563438483) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw531,pw123,![pw536,pw537,pw538,pw539]⟩

private def pw540 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap61Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw530.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw530 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011110 : Fin 3 → ℚ := ![(7191/65536:ℚ), (39349/131072:ℚ), (-15882553/16777216:ℚ)]

private def mixed_11000000000011110 : ℚ := (-3417/512:ℚ)

private def form_11000000000011110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011110 mixed_11000000000011110

private theorem check_11000000000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011110) (cross:=mixed_11000000000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011110) (ps:=profiles) box_11000000000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt120 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw110,pw71] (by decide +kernel) (gx:=gap61Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_11000000000011111 : RayRectangle := box_1100000000001111.half false true

private theorem check_11000000000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011111) (main:=2) ![⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9117258399952,9117258399961),
    (9629511313651,9629511313660),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111 :=
  adaptiveCornerCheck_split box_1100000000001111 false check_11000000000011110 check_11000000000011111

private theorem check_110000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111 :=
  adaptiveCornerCheck_split box_110000000000111 true check_1100000000001110 check_1100000000001111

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

private def pw541 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33157241/33554432:ℚ) (9813035216670,9813035216675) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (1970055/33554432:ℚ) (111810034089,111810034095) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (397191/33554432:ℚ) (8834311758,8834311762) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (31584377/33554432:ℚ) (9085545889963,9085545889972) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw3,pw541,![pw542,pw543,pw544,pw545]⟩

private def pw546 := cornerPower qLo qHi (33153917/33554432:ℚ) (9811476051072,9811476051077) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (1449091/33554432:ℚ) (68718586083,68718586088) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (662659/33554432:ℚ) (19883605939,19883605942) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (31843197/33554432:ℚ) (9203832071912,9203832071920) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw161,pw123,![pw546,pw547,pw548,pw549]⟩

private def pw550 := cornerPower qLo qHi (33332685/33554432:ℚ) (9895459197694,9895459197698) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (1794611/33554432:ℚ) (96444413947,96444413953) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (483891/33554432:ℚ) (12080372229,12080372232) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (31497677/33554432:ℚ) (9046048550185,9046048550194) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw161,pw541,![pw550,pw551,pw552,pw553]⟩

private def gap62Cap : ℚ := 4*(pw177.cert.values.hi)

private theorem gap62 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw124.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001000 : Fin 3 → ℚ := ![(-2665/65536:ℚ), (48195/131072:ℚ), (-15882763/16777216:ℚ)]

private def mixed_110000000001000 : ℚ := (-6507/1024:ℚ)

private def form_110000000001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000001000 mixed_110000000001000

private theorem check_110000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001000) (cross:=mixed_110000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001000) (ps:=profiles) box_110000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw124,pw71] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_110000000001001 : RayRectangle := box_11000000000100.half true true

private def box_1100000000010010 : RayRectangle := box_110000000001001.half false false

private def pw554 := cornerPower qLo qHi (16622907/16777216:ℚ) (9854615206308,9854615206312) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (940741/16777216:ℚ) (103947955123,103947955129) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (219845/16777216:ℚ) (10378733505,10378733508) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (15770939/16777216:ℚ) (9066176968851,9066176968860) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw177,pw541,![pw554,pw555,pw556,pw557]⟩

private def pw558 := cornerPower qLo qHi (8348243/8388608:ℚ) (9923840867306,9923840867309) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (564653/8388608:ℚ) (138857503542,138857503549) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (73133/8388608:ℚ) (5440620859,5440620862) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (7791187/8388608:ℚ) (8894969473044,8894969473054) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw177,pw65,![pw558,pw559,pw560,pw561]⟩

private def gap64Cap : ℚ := 4*(pw540.cert.values.hi)

private theorem gap64 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_uniform pw540 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw562 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw562.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw562 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010010 : Fin 3 → ℚ := ![(-1497/32768:ℚ), (121667/262144:ℚ), (-7979297/8388608:ℚ)]

private def mixed_1100000000010010 : ℚ := (-6681/1024:ℚ)

private def form_1100000000010010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010010 mixed_1100000000010010

private theorem check_1100000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010010) (cross:=mixed_1100000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010010) (ps:=profiles) box_1100000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt31 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw144,pw124,pw71] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1100000000010011 : RayRectangle := box_110000000001001.half false true

private theorem check_1100000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000010011) (main:=2) ![⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9057494418250,9057494418259),
    (9582488958570,9582488958580),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001001 :=
  adaptiveCornerCheck_split box_110000000001001 false check_1100000000010010 check_1100000000010011

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_split box_11000000000100 true check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private def box_110000000001010 : RayRectangle := box_11000000000101.half true false

private def pw563 := cornerPower qLo qHi (33501393/33554432:ℚ) (9974958314700,9974958314703) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (1625903/33554432:ℚ) (82474693977,82474693983) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (577327/33554432:ℚ) (15981084386,15981084390) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (31404241/33554432:ℚ) (9003553681263,9003553681272) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw136,pw541,![pw563,pw564,pw565,pw566]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw178.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001010 : Fin 3 → ℚ := ![(77/8192:ℚ), (24083/65536:ℚ), (-15889325/16777216:ℚ)]

private def mixed_110000000001010 : ℚ := (-3239/512:ℚ)

private def form_110000000001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000001010 mixed_110000000001010

private theorem check_110000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001010) (cross:=mixed_110000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001010) (ps:=profiles) box_110000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt127 pt117 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw124,pw71] (by decide +kernel) (gx:=gap66Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_110000000001011 : RayRectangle := box_11000000000101.half true true

private theorem check_110000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000001011) (main:=2) ![⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9535302314482,9535302314493),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_split box_11000000000101 true check_110000000001010 check_110000000001011

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def box_11000000000110 : RayRectangle := box_1100000000011.half true false

private def box_110000000001100 : RayRectangle := box_11000000000110.half false false

private def box_1100000000011000 : RayRectangle := box_110000000001100.half true false

private def box_11000000000110000 : RayRectangle := box_1100000000011000.half false false

private def pw567 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (33408697/33554432:ℚ) (9931248751286,9931248751290) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (1456455/33554432:ℚ) (69272900153,69272900158) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (670023/33554432:ℚ) (20234959982,20234959986) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (31573689/33554432:ℚ) (9080673397680,9080673397689) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw136,pw567,![pw568,pw569,pw570,pw571]⟩

private def pw572 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (33385041/33554432:ℚ) (9920105429680,9920105429683) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (1217967/33554432:ℚ) (52176233700,52176233704) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (824751/33554432:ℚ) (28126681325,28126681329) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (31681105/33554432:ℚ) (9129686525698,9129686525707) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw572,pw123,![pw573,pw574,pw575,pw576]⟩

private def pw577 := cornerPower qLo qHi (16743669/16777216:ℚ) (9968326310868,9968326310872) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (688907/16777216:ℚ) (63438880027,63438880032) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (361227/16777216:ℚ) (22801483184,22801483187) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (15760629/16777216:ℚ) (9056784900549,9056784900558) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw572,pw567,![pw577,pw578,pw579,pw580]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw162.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw124.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000110000 : Fin 3 → ℚ := ![(405/8192:ℚ), (705/2048:ℚ), (-15887157/16777216:ℚ)]

private def mixed_11000000000110000 : ℚ := (-3269/512:ℚ)

private def form_11000000000110000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000110000 mixed_11000000000110000

private theorem check_11000000000110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000110000) (cross:=mixed_11000000000110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000110000) (ps:=profiles) box_11000000000110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw110,pw124,pw71] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_11000000000110001 : RayRectangle := box_1100000000011000.half false true

private theorem check_11000000000110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000110001) (main:=2) ![⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9117258399952,9117258399961),
    (9629511313651,9629511313660),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011000 :=
  adaptiveCornerCheck_split box_1100000000011000 false check_11000000000110000 check_11000000000110001

private def box_1100000000011001 : RayRectangle := box_110000000001100.half true true

private theorem check_1100000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000011001) (main:=2) ![⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9582488958570,9582488958580),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001100 :=
  adaptiveCornerCheck_split box_110000000001100 true check_1100000000011000 check_1100000000011001

private def box_110000000001101 : RayRectangle := box_11000000000110.half false true

private theorem check_110000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000001101) (main:=2) ![⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9535302314482,9535302314493),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110 :=
  adaptiveCornerCheck_split box_11000000000110 false check_110000000001100 check_110000000001101

private def box_11000000000111 : RayRectangle := box_1100000000011.half true true

private theorem check_11000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000111) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9440428223900,9440428223913),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_split box_1100000000011 true check_11000000000110 check_11000000000111

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def pw581 := cornerPower qLo qHi (8305421/8388608:ℚ) (9843281112558,9843281112562) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (148723/8388608:ℚ) (16758553440,16758553444) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (345331/8388608:ℚ) (63695218846,63695218851) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (7977741/8388608:ℚ) (9234896219020,9234896219028) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw123,pw161,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (1039963/1048576:ℚ) (9870124356707,9870124356711) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (8613/1048576:ℚ) (4950478046,4950478049) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (57765/1048576:ℚ) (101072968073,101072968079) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (990811/1048576:ℚ) (9141037890909,9141037890917) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw541,pw3,![pw585,pw586,pw587,pw588]⟩

private def pw589 := cornerPower qLo qHi (16719529/16777216:ℚ) (9945557273797,9945557273801) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (188759/16777216:ℚ) (8150902487,8150902491) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (844119/16777216:ℚ) (87542204112,87542204118) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (15802025/16777216:ℚ) (9094517025123,9094517025131) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw541,pw161,![pw589,pw590,pw591,pw592]⟩

private def shift_110000000010000 : Fin 3 → ℚ := ![(62831/262144:ℚ), (25013/131072:ℚ), (-15903661/16777216:ℚ)]

private def mixed_110000000010000 : ℚ := (-18061/2048:ℚ)

private def form_110000000010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000 mixed_110000000010000

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000) (cross:=mixed_110000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000) (ps:=profiles) box_110000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap63Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private def box_1100000000100010 : RayRectangle := box_110000000010001.half true false

private def box_11000000001000100 : RayRectangle := box_1100000000100010.half false false

private def pw593 := cornerPower qLo qHi (1042507/1048576:ℚ) (9908420174450,9908420174453) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (10165/1048576:ℚ) (6437093893,6437093896) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (55221/1048576:ℚ) (94109256723,94109256728) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (989259/1048576:ℚ) (9118354063129,9118354063138) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw541,pw177,![pw593,pw594,pw595,pw596]⟩

private def pw597 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (16681929/16777216:ℚ) (9910130950681,9910130950685) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (95287/16777216:ℚ) (2758490660,2758490663) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (1012791/16777216:ℚ) (116845938190,116845938197) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (15764425/16777216:ℚ) (9060242512848,9060242512857) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw597,pw3,![pw598,pw599,pw600,pw601]⟩

private def pw602 := cornerPower qLo qHi (16725335/16777216:ℚ) (9951031783279,9951031783282) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (117417/16777216:ℚ) (3840814907,3840814910) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (969385/16777216:ℚ) (109008917123,109008917129) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (15742295/16777216:ℚ) (9040092111166,9040092111175) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw597,pw177,![pw602,pw603,pw604,pw605]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw562.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw562 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000100 : Fin 3 → ℚ := ![(23015/65536:ℚ), (2069/8192:ℚ), (-3997837/4194304:ℚ)]

private def mixed_11000000001000100 : ℚ := (-1351/128:ℚ)

private def form_11000000001000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000100 mixed_11000000001000100

private theorem check_11000000001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000100) (cross:=mixed_11000000001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000100) (ps:=profiles) box_11000000001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt137 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap69Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_11000000001000101 : RayRectangle := box_1100000000100010.half false true

private theorem check_11000000001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001000101) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(508052633,508052636),
    (0,0),
    (390184423104,390184423130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9057494418250,9057494418259),
    (9606020550445,9606020550456),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010 :=
  adaptiveCornerCheck_split box_1100000000100010 false check_11000000001000100 check_11000000001000101

private def box_1100000000100011 : RayRectangle := box_110000000010001.half true true

private def box_11000000001000110 : RayRectangle := box_1100000000100011.half false false

private def pw606 := cornerPower qLo qHi (33534565/33554432:ℚ) (9990617335854,9990617335857) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (282011/33554432:ℚ) (5133764444,5133764448) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (1854875/33554432:ℚ) (101627745548,101627745555) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (31437413/33554432:ℚ) (9018631913838,9018631913848) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw597,pw161,![pw606,pw607,pw608,pw609]⟩

private def pw610 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw610.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw610 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000110 : Fin 3 → ℚ := ![(45687/131072:ℚ), (4267/16384:ℚ), (-1998983/2097152:ℚ)]

private def mixed_11000000001000110 : ℚ := (-5061/512:ℚ)

private def form_11000000001000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000110 mixed_11000000001000110

private theorem check_11000000001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000110) (cross:=mixed_11000000001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000110) (ps:=profiles) box_11000000001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt136 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_11000000001000111 : RayRectangle := box_1100000000100011.half false true

private theorem check_11000000001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001000111) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8997875622734,8997875622744),
    (9582488958570,9582488958580),
    (9652961488704,9652961488714)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011 :=
  adaptiveCornerCheck_split box_1100000000100011 false check_11000000001000110 check_11000000001000111

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_split box_110000000010001 true check_1100000000100010 check_1100000000100011

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private def box_110000000010010 : RayRectangle := box_11000000001001.half false false

private def box_1100000000100100 : RayRectangle := box_110000000010010.half false false

private def pw611 := cornerPower qLo qHi (33334541/33554432:ℚ) (9896332510222,9896332510226) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (482035/33554432:ℚ) (12007015156,12007015159) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (1530611/33554432:ℚ) (74945827612,74945827618) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (31761677/33554432:ℚ) (9166514810625,9166514810634) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw567,pw161,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (2092281/2097152:ℚ) (9963211508170,9963211508173) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (37639/2097152:ℚ) (17087102277,17087102281) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (86791/2097152:ℚ) (64231911857,64231911863) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (1977593/2097152:ℚ) (9111598247694,9111598247703) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw567,pw136,![pw615,pw616,pw617,pw618]⟩

private def shift_1100000000100100 : Fin 3 → ℚ := ![(26209/131072:ℚ), (29087/131072:ℚ), (-15891055/16777216:ℚ)]

private def mixed_1100000000100100 : ℚ := (-3997/512:ℚ)

private def form_1100000000100100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100 mixed_1100000000100100

private theorem check_1100000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100) (cross:=mixed_1100000000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100) (ps:=profiles) box_1100000000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt118 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap68Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_1100000000100101 : RayRectangle := box_110000000010010.half false true

private def box_11000000001001010 : RayRectangle := box_1100000000100101.half true false

private def pw619 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (16703289/16777216:ℚ) (9930250393490,9930250393493) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (270535/16777216:ℚ) (14419837459,14419837462) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (729287/16777216:ℚ) (69432709058,69432709063) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (15851321/16777216:ℚ) (9139525415105,9139525415114) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw567,pw619,![pw620,pw621,pw622,pw623]⟩

private def pw624 := cornerPower qLo qHi (33515465/33554432:ℚ) (9981599970894,9981599970897) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (432183/33554432:ℚ) (10099283672,10099283676) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (1611831/33554432:ℚ) (81346201127,81346201133) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (31549385/33554432:ℚ) (9069597174984,9069597174993) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw541,pw619,![pw624,pw625,pw626,pw627]⟩

private def pw628 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw628.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw178.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001010 : Fin 3 → ℚ := ![(35295/131072:ℚ), (15349/65536:ℚ), (-7967183/8388608:ℚ)]

private def mixed_11000000001001010 : ℚ := (-2185/256:ℚ)

private def form_11000000001001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001010 mixed_11000000001001010

private theorem check_11000000001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001010) (cross:=mixed_11000000001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001010) (ps:=profiles) box_11000000001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt143 pt136 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_11000000001001011 : RayRectangle := box_1100000000100101.half true true

private def box_110000000010010110 : RayRectangle := box_11000000001001011.half false false

private def pw629 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (33462057/33554432:ℚ) (9956401295567,9956401295570) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (485591/33554432:ℚ) (12147708102,12147708105) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (1534167/33554432:ℚ) (75221986030,75221986035) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (31627049/33554432:ℚ) (9105009000514,9105009000523) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw629,pw619,![pw630,pw631,pw632,pw633]⟩

private def pw634 := cornerPower qLo qHi (33534033/33554432:ℚ) (9990366130867,9990366130870) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (544687/33554432:ℚ) (14572918686,14572918690) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (1462191/33554432:ℚ) (69705806678,69705806683) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (31567953/33554432:ℚ) (9078058842659,9078058842668) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw629,pw136,![pw634,pw635,pw636,pw637]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw628.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw638 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw638.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw638 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010110 : Fin 3 → ℚ := ![(16231/65536:ℚ), (8099/32768:ℚ), (-7963279/8388608:ℚ)]

private def mixed_110000000010010110 : ℚ := (-1029/128:ℚ)

private def form_110000000010010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010110 mixed_110000000010010110

private theorem check_110000000010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010110) (cross:=mixed_110000000010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010110) (ps:=profiles) box_110000000010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt142 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_110000000010010111 : RayRectangle := box_11000000001001011.half false true

private theorem check_110000000010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010111) (main:=2) ![⟨(73146957020,73146957025),
    (1586520166651,1586520166707),
    (1669361864012,1669361864069)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9629511313651,9629511313660),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001011 :=
  adaptiveCornerCheck_split box_11000000001001011 false check_110000000010010110 check_110000000010010111

private theorem check_1100000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101 :=
  adaptiveCornerCheck_split box_1100000000100101 true check_11000000001001010 check_11000000001001011

private theorem check_110000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010 :=
  adaptiveCornerCheck_split box_110000000010010 false check_1100000000100100 check_1100000000100101

private def box_110000000010011 : RayRectangle := box_11000000001001.half false true

private theorem check_110000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010011) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9535302314482,9535302314493),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_split box_11000000001001 false check_110000000010010 check_110000000010011

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def box_110000000010100 : RayRectangle := box_11000000001010.half true false

private def box_1100000000101000 : RayRectangle := box_110000000010100.half false false

private def box_11000000001010000 : RayRectangle := box_1100000000101000.half true false

private def box_110000000010100000 : RayRectangle := box_11000000001010000.half false false

private def pw639 := cornerPower qLo qHi (2088733/2097152:ℚ) (9936446558114,9936446558118) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (49379/2097152:ℚ) (26274966861,26274966865) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (73955/2097152:ℚ) (49840756001,49840756006) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (1982237/2097152:ℚ) (9145534739029,9145534739037) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw123,pw572,![pw639,pw640,pw641,pw642]⟩

private def pw643 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (16708509/16777216:ℚ) (9935169513200,9935169513203) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (330851/16777216:ℚ) (19838112113,19838112117) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (658531/16777216:ℚ) (59062932937,59062932942) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (15856541/16777216:ℚ) (9144296196365,9144296196373) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw643,pw136,![pw644,pw645,pw646,pw647]⟩

private def pw648 := cornerPower qLo qHi (16741489/16777216:ℚ) (9966269328532,9966269328535) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (363407/16777216:ℚ) (23019969200,23019969204) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (625551/16777216:ℚ) (54443864758,54443864763) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (15823985/16777216:ℚ) (9114556884816,9114556884824) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw643,pw572,![pw648,pw649,pw650,pw651]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw124.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000 : Fin 3 → ℚ := ![(11671/65536:ℚ), (16469/65536:ℚ), (-15891177/16777216:ℚ)]

private def mixed_110000000010100000 : ℚ := (-1877/256:ℚ)

private def form_110000000010100000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000 mixed_110000000010100000

private theorem check_110000000010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000) (cross:=mixed_110000000010100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000) (ps:=profiles) box_110000000010100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap75Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_110000000010100001 : RayRectangle := box_11000000001010000.half false true

private def pw652 := cornerPower qLo qHi (16772191/16777216:ℚ) (9995253241754,9995253241757) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (332705/16777216:ℚ) (20014596902,20014596906) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (660385/16777216:ℚ) (59326702595,59326702600) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (15789151/16777216:ℚ) (9082776274010,9082776274019) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw567,pw572,![pw652,pw653,pw654,pw655]⟩

private def pw656 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (5/128:ℚ) pw656.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw656 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100001 : Fin 3 → ℚ := ![(6881/32768:ℚ), (8455/32768:ℚ), (-3977499/4194304:ℚ)]

private def mixed_110000000010100001 : ℚ := (-963/128:ℚ)

private def form_110000000010100001 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100001 mixed_110000000010100001

private theorem check_110000000010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100001) (cross:=mixed_110000000010100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100001) (ps:=profiles) box_110000000010100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt149 pt142 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap76Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_11000000001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000 :=
  adaptiveCornerCheck_split box_11000000001010000 false check_110000000010100000 check_110000000010100001

private def box_11000000001010001 : RayRectangle := box_1100000000101000.half true true

private def box_110000000010100010 : RayRectangle := box_11000000001010001.half false false

private def pw657 := cornerPower qLo qHi (33547035/33554432:ℚ) (9996506210662,9996506210665) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (793829/33554432:ℚ) (26473699123,26473699127) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (1187045/33554432:ℚ) (50092341074,50092341079) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (31580955/33554432:ℚ) (9083985748620,9083985748629) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw643,pw514,![pw657,pw658,pw659,pw660]⟩

private def pw661 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw661.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw661 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100010 : Fin 3 → ℚ := ![(1427/8192:ℚ), (17913/65536:ℚ), (-15898397/16777216:ℚ)]

private def mixed_110000000010100010 : ℚ := (-913/128:ℚ)

private def form_110000000010100010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100010 mixed_110000000010100010

private theorem check_110000000010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100010) (cross:=mixed_110000000010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100010) (ps:=profiles) box_110000000010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt122 pt149 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw124,pw110,pw71] (by decide +kernel) (gx:=gap75Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_110000000010100011 : RayRectangle := box_11000000001010001.half false true

private theorem check_110000000010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100011) (main:=2) ![⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9629511313651,9629511313660),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001 :=
  adaptiveCornerCheck_split box_11000000001010001 false check_110000000010100010 check_110000000010100011

private theorem check_1100000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000 :=
  adaptiveCornerCheck_split box_1100000000101000 true check_11000000001010000 check_11000000001010001

private def box_1100000000101001 : RayRectangle := box_110000000010100.half false true

private theorem check_1100000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101001) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9582488958570,9582488958580),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100 :=
  adaptiveCornerCheck_split box_110000000010100 false check_1100000000101000 check_1100000000101001

private def box_110000000010101 : RayRectangle := box_11000000001010.half true true

private theorem check_110000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010101) (main:=2) ![⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9535302314482,9535302314493),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_split box_11000000001010 true check_110000000010100 check_110000000010101

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001011) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9440428223900,9440428223913),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000011) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000001) (main:=2) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted (r:=box_110001) (main:=2) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted (r:=box_11001) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def pw662 := cornerPower qLo qHi (19090339/16777216:ℚ) (12271749503875,12271749503894) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (2313123/16777216:ℚ) (432619624530,432619624542) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (6075485/16777216:ℚ) (1998993204574,1998993204598) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (10701731/16777216:ℚ) (4903553582192,4903553582218) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw662,pw663,pw664,pw665]⟩

private def pw666 := cornerPower qLo qHi (3251075/2097152:ℚ) (20034210440077,20034210440174) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (943229/2097152:ℚ) (2818368535326,2818368535353) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (105347/2097152:ℚ) (87321552747,87321552753) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw666,pw667,pw668,pw668]⟩

private def pw669 := cornerPower qLo qHi (45332013/33554432:ℚ) (16109551690562,16109551690617) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (11777581/33554432:ℚ) (1902511938213,1902511938237) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (21776851/33554432:ℚ) (5039827404379,5039827404406) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw669,pw670,pw671,pw670]⟩

private def pw672 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw672,pw673,pw673,pw673]⟩

private def gap78Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap78 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw674 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw675 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(1237273/8388608:ℚ), (4281563/8388608:ℚ), (-14252127/16777216:ℚ)]

private def mixed_111 : ℚ := (-175701/262144:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw674,pw31,pw675,pw675] (by decide +kernel) (gx:=gap8Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)], ![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]]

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


end HlawkaExplicitHighZeroBox100100Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)], ![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox100100Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

