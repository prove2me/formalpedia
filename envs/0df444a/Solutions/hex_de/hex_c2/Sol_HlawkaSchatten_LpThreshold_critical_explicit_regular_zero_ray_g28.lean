-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:13:05.991544+00:00
-- url     : https://prove2.me/submissions/32e7e555-080e-4ce3-a921-6331e8eabe16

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

namespace HlawkaExplicitZeroBox010111Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)]⟩,
  ⟨![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)],![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)],![(21513889239173/48000000000000:ℚ), (39787303736599/96000000000000:ℚ), (2636983557011/19200000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (25946281/33554432:ℚ) (6652726511912,6652726511934) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (41162583/33554432:ℚ) (13825146607804,13825146607837) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5917305/16777216:ℚ) (1917133718686,1917133718710) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19248519/16777216:ℚ) (12433301908298,12433301908319) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (14305913/16777216:ℚ) (7768081148094,7768081148111) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (18942299/33554432:ℚ) (4040420289731,4040420289758) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (31389349/33554432:ℚ) (8996787596519,8996787596528) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (35719515/33554432:ℚ) (11041821080460,11041821080471) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (2580503/16777216:ℚ) (514518359427,514518359441) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14196713/16777216:ℚ) (7674310245093,7674310245109) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10969111/16777216:ℚ) (5099147843030,5099147843056) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(1813703/16777216:ℚ), (1022691/4194304:ℚ), (-5062307/8388608:ℚ)]

private def mixed_0000 : ℚ := (165189/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (1300711/8388608:ℚ) (521144852848,521144852862) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9185049/8388608:ℚ) (11546069643800,11546069643814) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7592167/8388608:ℚ) (8537541942892,8537541942904) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (8324161/33554432:ℚ) (1097611810454,1097611810473) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33618879/33554432:ℚ) (10030459000059,10030459000062) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25101377/33554432:ℚ) (6312650711664,6312650711687) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16712769/33554432:ℚ) (3313061544487,3313061544515) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (2029895/33554432:ℚ) (117240515895,117240515902) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (31524537/33554432:ℚ) (9058278190467,9058278190476) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (27195719/33554432:ℚ) (7167590871722,7167590871741) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (10418503/33554432:ℚ) (1566487390428,1566487390451) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_000100 : Fin 3 → ℚ := ![(2003249/8388608:ℚ), (1358855/4194304:ℚ), (-543731/2097152:ℚ)]

private def mixed_000100 : ℚ := (84375/262144:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw14] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw37 := cornerPower qLo qHi (67413/1048576:ℚ) (129107812697,129107812704) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1112235/1048576:ℚ) (10979175344222,10979175344232) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (984917/1048576:ℚ) (9055002544142,9055002544151) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (182809/33554432:ℚ) (2582482955,2582482959) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29542937/33554432:ℚ) (8172549499782,8172549499796) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29177319/33554432:ℚ) (8012824508552,8012824508567) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (8205799/33554432:ℚ) (1072978312670,1072978312690) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_0001010 : Fin 3 → ℚ := ![(616275/1048576:ℚ), (2687203/4194304:ℚ), (595805/524288:ℚ)]

private def mixed_0001010 : ℚ := (208231/131072:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def pw50 := cornerPower qLo qHi (806857/33554432:ℚ) (27165624707,27165624711) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (34844727/33554432:ℚ) (10616296940602,10616296940610) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32264137/33554432:ℚ) (9397413667085,9397413667092) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw50,pw51,pw52,pw50]⟩

private def pw53 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (417171/16777216:ℚ) (28646857917,28646857921) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (16360045/16777216:ℚ) (9608769996124,9608769996130) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (15097235/16777216:ℚ) (8460053050628,8460053050640) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (2514323/16777216:ℚ) (493761550965,493761550978) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw53,pw31,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (75215/33554432:ℚ) (632016391,632016394) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (31532495/33554432:ℚ) (9061902722371,9061902722380) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (31382065/33554432:ℚ) (8993478841529,8993478841538) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4119089/33554432:ℚ) (359898838680,359898838691) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw53,pw44,![pw58,pw59,pw60,pw61]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw63.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_000101100 : Fin 3 → ℚ := ![(6351777/8388608:ℚ), (827941/1048576:ℚ), (3224633/1048576:ℚ)]

private def mixed_000101100 : ℚ := (220401/65536:ℚ)

private def form_000101100 : CornerBilinear := cornerBilinearOf 0 shift_000101100 mixed_000101100

private theorem check_000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100) (cross:=mixed_000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100) (ps:=profiles) box_000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw65,pw48,pw46] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half true false

private def pw66 := cornerPower qLo qHi (242971/33554432:ℚ) (4053876058,4053876062) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (34360037/33554432:ℚ) (10383195413933,10383195413938) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (32748827/33554432:ℚ) (9622149045611,9622149045616) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw62,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (36457/2097152:ℚ) (16244462976,16244462980) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (1937001/2097152:ℚ) (8816956380920,8816956380930) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1995159/2097152:ℚ) (9240208312831,9240208312839) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (225687/2097152:ℚ) (292119648822,292119648832) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw53,pw62,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw74.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0001011010 : Fin 3 → ℚ := ![(10292349/16777216:ℚ), (663329/1048576:ℚ), (203357/262144:ℚ)]

private def mixed_0001011010 : ℚ := (55789/65536:ℚ)

private def form_0001011010 : CornerBilinear := cornerBilinearOf 0 shift_0001011010 mixed_0001011010

private theorem check_0001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011010) (cross:=mixed_0001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011010) (ps:=profiles) box_0001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw65,pw75,pw45] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0001011011 : RayRectangle := box_000101101.half true true

private def box_00010110110 : RayRectangle := box_0001011011.half false false

private theorem check_00010110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110110 :=
  adaptiveCornerCheck_omitted (r:=box_00010110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110111 : RayRectangle := box_0001011011.half false true

private def pw76 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (38861/16777216:ℚ) (665728927,665728930) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (16291789/16777216:ℚ) (9545308173001,9545308173007) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (16214067/16777216:ℚ) (9473234387419,9473234387426) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1009715/16777216:ℚ) (116283968378,116283968384) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw76,pw62,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (18223/1048576:ℚ) (16236695181,16236695185) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1001263/1048576:ℚ) (9294343849227,9294343849235) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1030353/1048576:ℚ) (9725955905193,9725955905198) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (47313/1048576:ℚ) (73662027479,73662027484) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw76,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1216261/33554432:ℚ) (52060447385,52060447390) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (30576389/33554432:ℚ) (8630283343546,8630283343557) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32338171/33554432:ℚ) (9431613956186,9431613956192) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2978043/33554432:ℚ) (215231802404,215231802413) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw53,pw81,![pw86,pw87,pw88,pw89]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := 4*(pw73.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw73 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110111 : Fin 3 → ℚ := ![(6697205/16777216:ℚ), (415451/1048576:ℚ), (-1894151/524288:ℚ)]

private def mixed_00010110111 : ℚ := (-127535/32768:ℚ)

private def form_00010110111 : CornerBilinear := cornerBilinearOf 0 shift_00010110111 mixed_00010110111

private theorem check_00010110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110111) (cross:=mixed_00010110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110111) (ps:=profiles) box_00010110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw75,pw75,pw45] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_split box_0001011011 false check_00010110110 check_00010110111

private theorem check_000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 true check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw90 := cornerPower qLo qHi (2814399/33554432:ℚ) (196790019228,196790019236) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (27980223/33554432:ℚ) (7498052677418,7498052677436) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (30740033/33554432:ℚ) (8703605753012,8703605753023) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (5574209/33554432:ℚ) (581321122319,581321122333) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw81,![pw90,pw91,pw92,pw93]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(4373989/16777216:ℚ), (249507/1048576:ℚ), (-502545/262144:ℚ)]

private def mixed_00010111 : ℚ := (-580987/262144:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 0 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw75,pw48,pw33] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw94 := cornerPower qLo qHi (6142147/33554432:ℚ) (677956145293,677956145308) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (22919363/33554432:ℚ) (5465295650389,5465295650414) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (27412285/33554432:ℚ) (7258266622220,7258266622238) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (10635069/33554432:ℚ) (1618409908696,1618409908719) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw81,![pw94,pw95,pw96,pw97]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_00011 : Fin 3 → ℚ := ![(3979573/16777216:ℚ), (216639/1048576:ℚ), (-3243731/8388608:ℚ)]

private def mixed_00011 : ℚ := (-164593/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt17 pt3 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw98,pw99,pw100] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half true false

private def box_00100000000 : RayRectangle := box_0010000000.half false false

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(13717421123,13717421127),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000001 : RayRectangle := box_0010000000.half false true

private def box_001000000010 : RayRectangle := box_00100000001.half true false

private def pw101 := cornerPower qLo qHi (222095/8388608:ℚ) (31642779044,31642779049) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (7955343/8388608:ℚ) (9193835797049,9193835797057) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (8297585/8388608:ℚ) (9828565722458,9828565722463) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (302193/8388608:ℚ) (51553292711,51553292716) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw76,pw73,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (389031/8388608:ℚ) (76935449084,76935449089) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7597991/8388608:ℚ) (8547924513053,8547924513065) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8130649/8388608:ℚ) (9517008984656,9517008984662) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (659545/8388608:ℚ) (177621424688,177621424696) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw53,pw73,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap13Cap : ℚ := 4*(pw109.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw109 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000010 : Fin 3 → ℚ := ![(6697205/16777216:ℚ), (415451/1048576:ℚ), (-562385/262144:ℚ)]

private def mixed_001000000010 : ℚ := (-34619/16384:ℚ)

private def form_001000000010 : CornerBilinear := cornerBilinearOf 0 shift_001000000010 mixed_001000000010

private theorem check_001000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000010) (cross:=mixed_001000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000010) (ps:=profiles) box_001000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw48,pw75,pw64] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_001000000011 : RayRectangle := box_00100000001.half true true

private def pw110 := cornerPower qLo qHi (1212457/33554432:ℚ) (51802611725,51802611730) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (31621161/33554432:ℚ) (9102322512843,9102322512852) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33390551/33554432:ℚ) (9922700540614,9922700540618) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (884695/33554432:ℚ) (31434998531,31434998535) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw76,pw62,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (953467/16777216:ℚ) (106185483391,106185483397) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (15109243/16777216:ℚ) (8470720641480,8470720641492) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (16348037/16777216:ℚ) (9597594167783,9597594167789) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1143685/16777216:ℚ) (141670161332,141670161340) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw53,pw62,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw118.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000011 : Fin 3 → ℚ := ![(1649437/4194304:ℚ), (407565/1048576:ℚ), (-28933/16384:ℚ)]

private def mixed_001000000011 : ℚ := (-26733/16384:ℚ)

private def form_001000000011 : CornerBilinear := cornerBilinearOf 0 shift_001000000011 mixed_001000000011

private theorem check_001000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000011) (cross:=mixed_001000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000011) (ps:=profiles) box_001000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw48,pw75,pw64] (by decide +kernel) (gx:=gap7Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_split box_00100000001 true check_001000000010 check_001000000011

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 false check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half true true

private def box_00100000010 : RayRectangle := box_0010000001.half false false

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_omitted (r:=box_00100000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000011 : RayRectangle := box_0010000001.half false true

private def box_001000000110 : RayRectangle := box_00100000011.half false false

private theorem check_001000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000110 :=
  adaptiveCornerCheck_omitted (r:=box_001000000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000111 : RayRectangle := box_00100000011.half false true

private def pw119 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1553285/33554432:ℚ) (76713100271,76713100277) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (30913413/33554432:ℚ) (8781539966954,8781539966965) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (33049723/33554432:ℚ) (9762648870513,9762648870518) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1592443/33554432:ℚ) (79800816404,79800816409) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw119,pw62,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (2262059/33554432:ℚ) (139193536419,139193536426) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (30573611/33554432:ℚ) (8629040608484,8629040608495) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (33389525/33554432:ℚ) (9922217294080,9922217294083) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (883669/33554432:ℚ) (31377236978,31377236982) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw119,pw44,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (2633845/33554432:ℚ) (177159054101,177159054108) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (29896821/33554432:ℚ) (8328253657976,8328253657989) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33017739/33554432:ℚ) (9747678634301,9747678634306) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1560459/33554432:ℚ) (77275421719,77275421725) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw53,pw44,![pw128,pw129,pw130,pw131]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw74.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000111 : Fin 3 → ℚ := ![(6202857/16777216:ℚ), (23597/65536:ℚ), (-710459/524288:ℚ)]

private def mixed_001000000111 : ℚ := (-18137/16384:ℚ)

private def form_001000000111 : CornerBilinear := cornerBilinearOf 0 shift_001000000111 mixed_001000000111

private theorem check_001000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000111) (cross:=mixed_001000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000111) (ps:=profiles) box_001000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw99,pw75,pw64] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_split box_00100000011 false check_001000000110 check_001000000111

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 false check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 true check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def box_00100000110 : RayRectangle := box_0010000011.half true false

private def box_001000001100 : RayRectangle := box_00100000110.half false false

private theorem check_001000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001100 :=
  adaptiveCornerCheck_omitted (r:=box_001000001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001101 : RayRectangle := box_00100000110.half false true

private def box_0010000011010 : RayRectangle := box_001000001101.half false false

private theorem check_0010000011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000011010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011011 : RayRectangle := box_001000001101.half false true

private def pw132 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1223433/16777216:ℚ) (157643551021,157643551028) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (15117065/16777216:ℚ) (8477672168355,8477672168367) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (16602359/16777216:ℚ) (9835314901278,9835314901282) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (611575/16777216:ℚ) (52528586147,52528586152) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw132,pw44,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1596477/16777216:ℚ) (240364374018,240364374027) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (14965821/16777216:ℚ) (8343632975343,8343632975356) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (16753603/16777216:ℚ) (9977701717501,9977701717504) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (238531/16777216:ℚ) (11811275141,11811275144) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw132,pw137,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (423315/4194304:ℚ) (263865917608,263865917618) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (3700115/4194304:ℚ) (8197986900382,8197986900396) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4164205/4194304:ℚ) (9886499506634,9886499506638) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (100973/4194304:ℚ) (27215109042,27215109046) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw53,pw137,![pw142,pw143,pw144,pw145]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw63.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000011011 : Fin 3 → ℚ := ![(5915641/16777216:ℚ), (88339/262144:ℚ), (-597259/524288:ℚ)]

private def mixed_0010000011011 : ℚ := (-6587/8192:ℚ)

private def form_0010000011011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011011 mixed_0010000011011

private theorem check_0010000011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011011) (cross:=mixed_0010000011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011011) (ps:=profiles) box_0010000011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw36,pw75,pw63] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001101 :=
  adaptiveCornerCheck_split box_001000001101 false check_0010000011010 check_0010000011011

private theorem check_00100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_split box_00100000110 false check_001000001100 check_001000001101

private def box_00100000111 : RayRectangle := box_0010000011.half true true

private theorem check_00100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_omitted (r:=box_00100000111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 true check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def pw146 := cornerPower qLo qHi (1048795/8388608:ℚ) (370492980387,370492980398) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (6815963/8388608:ℚ) (7196072654382,7196072654401) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7864101/8388608:ℚ) (9027268406469,9027268406478) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1048357/8388608:ℚ) (370247775329,370247775340) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw22,pw44,![pw146,pw147,pw148,pw149]⟩

private def gap19Cap : ℚ := 4*(pw62.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_001000010 : Fin 3 → ℚ := ![(4373989/16777216:ℚ), (249507/1048576:ℚ), (-111387/1048576:ℚ)]

private def mixed_001000010 : ℚ := (36803/131072:ℚ)

private def form_001000010 : CornerBilinear := cornerBilinearOf 0 shift_001000010 mixed_001000010

private theorem check_001000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010) (cross:=mixed_001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010) (ps:=profiles) box_001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt25 pt17 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw99,pw75,pw150] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001000011 : RayRectangle := box_00100001.half true true

private def box_0010000110 : RayRectangle := box_001000011.half false false

private def box_00100001100 : RayRectangle := box_0010000110.half true false

private def pw151 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3401129/33554432:ℚ) (265672327999,265672328008) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (28566953/33554432:ℚ) (7748780452043,7748780452059) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (32250455/33554432:ℚ) (9391098236051,9391098236058) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2890327/33554432:ℚ) (205270865868,205270865876) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw151,pw44,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (1044171/8388608:ℚ) (367907355847,367907355858) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (7073483/8388608:ℚ) (7631731595030,7631731595047) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (8130869/8388608:ℚ) (9517417135196,9517417135203) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (528693/8388608:ℚ) (125104856333,125104856340) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw151,pw137,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw160.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001100 : Fin 3 → ℚ := ![(5547385/16777216:ℚ), (81763/262144:ℚ), (-548707/524288:ℚ)]

private def mixed_00100001100 : ℚ := (-715/1024:ℚ)

private def form_00100001100 : CornerBilinear := cornerBilinearOf 0 shift_00100001100 mixed_00100001100

private theorem check_00100001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001100) (cross:=mixed_00100001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001100) (ps:=profiles) box_00100001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw36,pw75,pw64] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_00100001101 : RayRectangle := box_0010000110.half true true

private def box_001000011010 : RayRectangle := box_00100001101.half false false

private def box_0010000110100 : RayRectangle := box_001000011010.half false false

private theorem check_0010000110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000110100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000110100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7978319795984,7978319795999),
    (9248618931175,9248618931191),
    (9151649036351,9151649036368)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000110101 : RayRectangle := box_001000011010.half false true

private def pw161 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (223859/2097152:ℚ) (288378386331,288378386341) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (1829491/2097152:ℚ) (8054012654400,8054012654414) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (2069901/2097152:ℚ) (9794829547688,9794829547692) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (71053/2097152:ℚ) (46776729605,46776729609) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw161,pw137,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (2179551/16777216:ℚ) (393698675813,393698675825) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (14500319/16777216:ℚ) (7936056799376,7936056799391) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16694817/16777216:ℚ) (9922268632724,9922268632728) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (179745/16777216:ℚ) (7542648996,7542649000) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw161,pw31,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3778555/33554432:ℚ) (313894204862,313894204872) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (28944379/33554432:ℚ) (7911669614866,7911669614881) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (32921605/33554432:ℚ) (9702733805353,9702733805358) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1464325/33554432:ℚ) (69867117522,69867117528) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw170,pw137,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (2280355/16777216:ℚ) (422946435065,422946435077) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (14338979/16777216:ℚ) (7796558016541,7796558016557) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16594013/16777216:ℚ) (9827479667170,9827479667174) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (341085/16777216:ℚ) (20819469649,20819469653) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw170,pw31,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw179.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw64.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000110101 : Fin 3 → ℚ := ![(2747223/8388608:ℚ), (19931/65536:ℚ), (-516905/524288:ℚ)]

private def mixed_0010000110101 : ℚ := (-4797/8192:ℚ)

private def form_0010000110101 : CornerBilinear := cornerBilinearOf 0 shift_0010000110101 mixed_0010000110101

private theorem check_0010000110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000110101) (cross:=mixed_0010000110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000110101) (ps:=profiles) box_0010000110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw75,pw63] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_001000011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011010 :=
  adaptiveCornerCheck_split box_001000011010 false check_0010000110100 check_0010000110101

private def box_001000011011 : RayRectangle := box_00100001101.half false true

private def pw180 := cornerPower qLo qHi (4967815/33554432:ℚ) (484328150925,484328150937) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (28036487/33554432:ℚ) (7521963922436,7521963922454) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (32780921/33554432:ℚ) (9637099129133,9637099129139) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1323641/33554432:ℚ) (59531229827,59531229832) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw151,pw31,![pw180,pw181,pw182,pw183]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw160.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000011011 : Fin 3 → ℚ := ![(5322699/16777216:ℚ), (153087/524288:ℚ), (-500219/524288:ℚ)]

private def mixed_001000011011 : ℚ := (-561/1024:ℚ)

private def form_001000011011 : CornerBilinear := cornerBilinearOf 0 shift_001000011011 mixed_001000011011

private theorem check_001000011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000011011) (cross:=mixed_001000011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000011011) (ps:=profiles) box_001000011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt31 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw75,pw64] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_00100001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001101 :=
  adaptiveCornerCheck_split box_00100001101 false check_001000011010 check_001000011011

private theorem check_0010000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000110 :=
  adaptiveCornerCheck_split box_0010000110 true check_00100001100 check_00100001101

private def box_0010000111 : RayRectangle := box_001000011.half false true

private def pw184 := cornerPower qLo qHi (90571/524288:ℚ) (618497715591,618497715605) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (418251/524288:ℚ) (6989771626250,6989771626270) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (499253/524288:ℚ) (9253813878492,9253813878500) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (40501/524288:ℚ) (172725552971,172725552979) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw184,pw185,pw186,pw187]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw63.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000111 : Fin 3 → ℚ := ![(1267731/4194304:ℚ), (289203/1048576:ℚ), (-242231/262144:ℚ)]

private def mixed_0010000111 : ℚ := (-17339/32768:ℚ)

private def form_0010000111 : CornerBilinear := cornerBilinearOf 0 shift_0010000111 mixed_0010000111

private theorem check_0010000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000111) (cross:=mixed_0010000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000111) (ps:=profiles) box_0010000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt36 pt29 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw17,pw75,pw45] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_001000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_split box_001000011 false check_0010000110 check_0010000111

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000101 : RayRectangle := box_00100010.half false true

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def box_001000110 : RayRectangle := box_00100011.half false false

private def box_0010001100 : RayRectangle := box_001000110.half true false

private def box_00100011000 : RayRectangle := box_0010001100.half false false

private theorem check_00100011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011000 :=
  adaptiveCornerCheck_omitted (r:=box_00100011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100011001 : RayRectangle := box_0010001100.half false true

private def box_001000110010 : RayRectangle := box_00100011001.half true false

private def pw188 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (5357017/33554432:ℚ) (545832380964,545832380978) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (28425689/33554432:ℚ) (7688136023152,7688136023168) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33440295/33554432:ℚ) (9946140407951,9946140407954) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (114137/33554432:ℚ) (1224052119,1224052122) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw170,pw188,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (2885895/16777216:ℚ) (614316618696,614316618711) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (13895943/16777216:ℚ) (7418217313039,7418217313057) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (16512761/16777216:ℚ) (9751320717266,9751320717271) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (259833/16777216:ℚ) (13526247108,13526247112) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw151,pw188,![pw193,pw194,pw195,pw196]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw45.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000110010 : Fin 3 → ℚ := ![(5238043/16777216:ℚ), (147855/524288:ℚ), (-479055/524288:ℚ)]

private def mixed_001000110010 : ℚ := (-1917/4096:ℚ)

private def form_001000110010 : CornerBilinear := cornerBilinearOf 0 shift_001000110010 mixed_001000110010

private theorem check_001000110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000110010) (cross:=mixed_001000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000110010) (ps:=profiles) box_001000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt38 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw17,pw75,pw63] (by decide +kernel) (gx:=gap23Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_001000110011 : RayRectangle := box_00100011001.half true true

private theorem check_001000110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110011 :=
  adaptiveCornerCheck_omitted (r:=box_001000110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011001 :=
  adaptiveCornerCheck_split box_00100011001 true check_001000110010 check_001000110011

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_split box_0010001100 false check_00100011000 check_00100011001

private def box_0010001101 : RayRectangle := box_001000110.half true true

private theorem check_0010001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001101 :=
  adaptiveCornerCheck_omitted (r:=box_0010001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110 :=
  adaptiveCornerCheck_split box_001000110 true check_0010001100 check_0010001101

private def box_001000111 : RayRectangle := box_00100011.half false true

private def box_0010001110 : RayRectangle := box_001000111.half true false

private def pw197 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (3293307/16777216:ℚ) (757342876039,757342876055) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (13779067/16777216:ℚ) (7319570075575,7319570075593) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (16629637/16777216:ℚ) (9860939589453,9860939589457) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (147579/16777216:ℚ) (5518232372,5518232376) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw151,pw197,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (3720695/16777216:ℚ) (918930454976,918930454994) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (13157879/16777216:ℚ) (6803502604062,6803502604082) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (16202249/16777216:ℚ) (9462292891725,9462292891731) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (473609/16777216:ℚ) (35028188494,35028188498) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw22,pw197,![pw202,pw203,pw204,pw205]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001110 : Fin 3 → ℚ := ![(618843/2097152:ℚ), (271941/1048576:ℚ), (-454417/524288:ℚ)]

private def mixed_0010001110 : ℚ := (-26047/65536:ℚ)

private def form_0010001110 : CornerBilinear := cornerBilinearOf 0 shift_0010001110 mixed_0010001110

private theorem check_0010001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001110) (cross:=mixed_0010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001110) (ps:=profiles) box_0010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt40 pt37 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw179,pw75,pw64] (by decide +kernel) (gx:=gap24Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_0010001111 : RayRectangle := box_001000111.half true true

private def box_00100011110 : RayRectangle := box_0010001111.half false false

private theorem check_00100011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011110 :=
  adaptiveCornerCheck_omitted (r:=box_00100011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100011111 : RayRectangle := box_0010001111.half false true

private def pw206 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3506039/16777216:ℚ) (836332546581,836332546598) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (13467511/16777216:ℚ) (7058996650395,7058996650415) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (16416905/16777216:ℚ) (9661754660581,9661754660586) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (163977/16777216:ℚ) (6521166526,6521166529) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw206,pw197,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (8679283/33554432:ℚ) (1172749739411,1172749739431) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (26505075/33554432:ℚ) (6881241294751,6881241294772) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33263757/33554432:ℚ) (9863046326752,9863046326756) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1339251/33554432:ℚ) (60647809060,60647809065) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw206,pw13,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (9118799/33554432:ℚ) (1268261483722,1268261483743) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (25896015/33554432:ℚ) (6632310465103,6632310465124) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (32824241/33554432:ℚ) (9657292109006,9657292109011) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (730191/33554432:ℚ) (23189723552,23189723556) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw215,pw216,pw217,pw218]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw150.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw219 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_00100011111 : Fin 3 → ℚ := ![(4799253/16777216:ℚ), (31397/131072:ℚ), (-873729/1048576:ℚ)]

private def mixed_00100011111 : ℚ := (-2551/8192:ℚ)

private def form_00100011111 : CornerBilinear := cornerBilinearOf 0 shift_00100011111 mixed_00100011111

private theorem check_00100011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011111) (cross:=mixed_00100011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011111) (ps:=profiles) box_00100011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw160,pw75,pw63] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_0010001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001111 :=
  adaptiveCornerCheck_split box_0010001111 false check_00100011110 check_00100011111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_split box_001000111 true check_0010001110 check_0010001111

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def pw220 := cornerPower qLo qHi (4736495/16777216:ℚ) (1347221604643,1347221604665) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (11027951/16777216:ℚ) (5142568677073,5142568677099) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (14137873/16777216:ℚ) (7623958315211,7623958315228) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (3652113/16777216:ℚ) (892229058589,892229058607) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw220,pw221,pw222,pw223]⟩

private def gap30Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0010010 : Fin 3 → ℚ := ![(3979573/16777216:ℚ), (216639/1048576:ℚ), (-1931087/2097152:ℚ)]

private def mixed_0010010 : ℚ := (-174349/262144:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 0 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt37 pt18 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw179,pw48,pw224] (by decide +kernel) (gx:=gap11Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_0010011 : RayRectangle := box_001001.half true true

private def pw225 := cornerPower qLo qHi (6373591/16777216:ℚ) (2156669864000,2156669864025) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (10567895/16777216:ℚ) (4806713622454,4806713622481) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (14597929/16777216:ℚ) (8020895487940,8020895487955) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (2015017/16777216:ℚ) (347644404239,347644404250) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw225,pw226,pw227,pw228]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw229 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw230 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_0010011 : Fin 3 → ℚ := ![(391175/2097152:ℚ), (469795/4194304:ℚ), (-540457/1048576:ℚ)]

private def mixed_0010011 : ℚ := (48063/524288:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw160,pw75,pw230] (by decide +kernel) (gx:=gap11Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def box_00101010 : RayRectangle := box_0010101.half true false

private theorem check_00101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_omitted (r:=box_00101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101011 : RayRectangle := box_0010101.half true true

private theorem check_00101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_omitted (r:=box_00101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 true check_00101010 check_00101011

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def box_0010110 : RayRectangle := box_001011.half false false

private def box_00101100 : RayRectangle := box_0010110.half true false

private def box_001011000 : RayRectangle := box_00101100.half false false

private def box_0010110000 : RayRectangle := box_001011000.half true false

private theorem check_0010110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110000 :=
  adaptiveCornerCheck_omitted (r:=box_0010110000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010110001 : RayRectangle := box_001011000.half true true

private theorem check_0010110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110001 :=
  adaptiveCornerCheck_omitted (r:=box_0010110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011000 :=
  adaptiveCornerCheck_split box_001011000 true check_0010110000 check_0010110001

private def box_001011001 : RayRectangle := box_00101100.half false true

private def pw231 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (10007521/33554432:ℚ) (1469682907512,1469682907534) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (24687585/33554432:ℚ) (6148511837222,6148511837245) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (31935519/33554432:ℚ) (9246161674252,9246161674260) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (478239/33554432:ℚ) (11857495209,11857495213) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw231,pw13,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (6732613/16777216:ℚ) (2352366154048,2352366154073) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (11975493/16777216:ℚ) (5860295247857,5860295247881) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (16336059/16777216:ℚ) (9586451043287,9586451043292) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1489733/16777216:ℚ) (215394829600,215394829608) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw231,pw236,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5454369/16777216:ℚ) (1684912378217,1684912378240) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (11745825/16777216:ℚ) (5683163623584,5683163623609) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (15517151/16777216:ℚ) (8836031080496,8836031080506) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (837087/16777216:ℚ) (86389146619,86389146625) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw241,pw13,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (14395133/33554432:ℚ) (2615002206802,2615002206829) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (22783741/33554432:ℚ) (5414126601501,5414126601526) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (31742211/33554432:ℚ) (9157612173595,9157612173603) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (1812221/33554432:ℚ) (97948691842,97948691849) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw241,pw236,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw250.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw250 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_001011001 : Fin 3 → ℚ := ![(2201449/8388608:ℚ), (204739/1048576:ℚ), (-1676143/2097152:ℚ)]

private def mixed_001011001 : ℚ := (-14345/65536:ℚ)

private def form_001011001 : CornerBilinear := cornerBilinearOf 0 shift_001011001 mixed_001011001

private theorem check_001011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011001) (cross:=mixed_001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011001) (ps:=profiles) box_001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw32,pw75,pw64] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_00101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101100 :=
  adaptiveCornerCheck_split box_00101100 false check_001011000 check_001011001

private def box_00101101 : RayRectangle := box_0010110.half true true

private theorem check_00101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101101 :=
  adaptiveCornerCheck_omitted (r:=box_00101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_split box_0010110 true check_00101100 check_00101101

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw252 := cornerPower qLo qHi (17941111/33554432:ℚ) (3707215317979,3707215318006) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (22135415/33554432:ℚ) (5171983745647,5171983745673) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (32390537/33554432:ℚ) (9455832306276,9455832306282) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (5358199/33554432:ℚ) (546023278695,546023278708) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw241,pw3,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (9938167/16777216:ℚ) (4360717602554,4360717602581) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (15227657/16777216:ℚ) (8576181908984,8576181908996) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1549559/16777216:ℚ) (229264928148,229264928157) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw256,pw256,pw257,pw258]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw259 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw260 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_0010111 : Fin 3 → ℚ := ![(2096263/8388608:ℚ), (355487/2097152:ℚ), (-830491/1048576:ℚ)]

private def mixed_0010111 : ℚ := (-96779/524288:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt46 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw259,pw260,pw48,pw150] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

private def pw261 := cornerPower qLo qHi (14209791/33554432:ℚ) (2561839421348,2561839421374) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (30987007/33554432:ℚ) (8814697889957,8814697889967) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (36121857/33554432:ℚ) (11239598053929,11239598053940) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw261,pw262,pw263,pw261]⟩

private def pw264 := cornerPower qLo qHi (21236133/33554432:ℚ) (4842932757045,4842932757071) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (29624741/33554432:ℚ) (8208445732415,8208445732429) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (37484123/33554432:ℚ) (11918803910094,11918803910111) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw264,pw265,pw266,pw264]⟩

private def pw267 := cornerPower qLo qHi (7967357/16777216:ℚ) (3071950561525,3071950561553) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (14258813/16777216:ℚ) (7727584462820,7727584462837) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (17198467/16777216:ℚ) (10400873034687,10400873034693) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (5870205/16777216:ℚ) (1893003848476,1893003848500) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw53,pw3,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (11518165/16777216:ℚ) (5509568835939,5509568835965) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (13615317/16777216:ℚ) (7182181255594,7182181255613) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (17841963/16777216:ℚ) (11024389236323,11024389236333) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (9421013/16777216:ℚ) (4006573036443,4006573036471) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw53,pw22,![pw271,pw272,pw273,pw274]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw275 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_0011000 : Fin 3 → ℚ := ![(4025109/16777216:ℚ), (522777/2097152:ℚ), (-1717115/2097152:ℚ)]

private def mixed_0011000 : ℚ := (-37637/262144:ℚ)

private def form_0011000 : CornerBilinear := cornerBilinearOf 0 shift_0011000 mixed_0011000

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000) (cross:=mixed_0011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000) (ps:=profiles) box_0011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw275,pw99,pw47,pw100] (by decide +kernel) (gx:=gap4Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_0011001 : RayRectangle := box_001100.half false true

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def pw276 := cornerPower qLo qHi (14209277/16777216:ℚ) (7685077645289,7685077645305) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (19345155/16777216:ℚ) (12532381429188,12532381429210) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw276,pw276,pw277,pw276]⟩

private def pw278 := cornerPower qLo qHi (24866235/33554432:ℚ) (6219181126407,6219181126430) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33854021/33554432:ℚ) (10141881643447,10141881643451) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (16477627/33554432:ℚ) (3239485585465,3239485585492) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw278,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (32163609/33554432:ℚ) (9351047820050,9351047820058) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (23775001/33554432:ℚ) (5792193939182,5792193939207) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (34945255/33554432:ℚ) (10664882609845,10664882609853) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw281,pw282,pw283,pw282]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001101 : Fin 3 → ℚ := ![(1973687/8388608:ℚ), (909061/4194304:ℚ), (-3447929/4194304:ℚ)]

private def mixed_001101 : ℚ := (-114953/1048576:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw36,pw35,pw17] (by decide +kernel) (gx:=gap1Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_omitted (r:=box_0011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_omitted (r:=box_0011101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_omitted (r:=box_0011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_omitted (r:=box_0011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw284 := cornerPower qLo qHi (12466517/33554432:ℚ) (2081893855568,2081893855593) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (21087915/33554432:ℚ) (4789468366915,4789468366941) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (46020949/33554432:ℚ) (16499312764573,16499312764632) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw81,pw0,![pw284,pw285,pw284,pw286]⟩

private def pw287 := cornerPower qLo qHi (3391177/8388608:ℚ) (2379971377174,2379971377200) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (4997431/8388608:ℚ) (4400212308766,4400212308794) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw81,pw81,![pw287,pw287,pw288,pw288]⟩

private def gap38Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw289 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(803127/4194304:ℚ), (966047/8388608:ℚ), (-9254009/16777216:ℚ)]

private def mixed_010 : ℚ := (-946779/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt18 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw259,pw99,pw179,pw289] (by decide +kernel) (gx:=gap12Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw290 := cornerPower qLo qHi (9744557/33554432:ℚ) (1408946451097,1408946451118) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (18133165/33554432:ℚ) (3770310535750,3770310535778) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (23809875/33554432:ℚ) (5805665860874,5805665860898) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (15421267/33554432:ℚ) (2916549637773,2916549637801) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw13,pw81,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (8385351/16777216:ℚ) (3331282283220,3331282283247) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (12586169/16777216:ℚ) (6340958877712,6340958877734) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (4197561/16777216:ℚ) (1112478943712,1112478943732) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw294,pw294,pw295,pw296]⟩

private def gap39Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw297 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(3430249/16777216:ℚ), (295947/2097152:ℚ), (-3252951/4194304:ℚ)]

private def mixed_011000 : ℚ := (-210555/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 0 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt46 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw275,pw17,pw297] (by decide +kernel) (gx:=gap2Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw298 := cornerPower qLo qHi (23720145/33554432:ℚ) (5771026300855,5771026300880) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (15331537/33554432:ℚ) (2889698316943,2889698316971) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (26611503/33554432:ℚ) (6925086499841,6925086499862) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1445679/33554432:ℚ) (68462310468,68462310474) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw298,pw299,pw300,pw301]⟩

private def shift_011001 : Fin 3 → ℚ := ![(344091/2097152:ℚ), (-8925/4194304:ℚ), (-1287715/2097152:ℚ)]

private def mixed_011001 : ℚ := (179709/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 0 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt52 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw260,pw100,pw99,pw219] (by decide +kernel) (gx:=gap2Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_omitted (r:=box_0110100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_omitted (r:=box_0110101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw302 := cornerPower qLo qHi (10887827/16777216:ℚ) (5039388341477,5039388341503) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (8790675/16777216:ℚ) (3590084874596,3590084874623) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (14277997/16777216:ℚ) (7744069478993,7744069479009) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (402067/16777216:ℚ) (27020460126,27020460130) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw236,pw3,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (2270259/2097152:ℚ) (11339523912978,11339523912991) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (959539/2097152:ℚ) (2896000271080,2896000271108) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1924045/2097152:ℚ) (8723668003590,8723668003601) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw236,pw0,![pw306,pw307,pw308,pw307]⟩

private def pw309 := cornerPower qLo qHi (19204053/16777216:ℚ) (12387809116896,12387809116917) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (6621141/16777216:ℚ) (2290934394434,2290934394459) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (14350379/16777216:ℚ) (7806384757189,7806384757205) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw309,pw310,pw311,pw310]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw312 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_011011 : Fin 3 → ℚ := ![(258437/1048576:ℚ), (73033/524288:ℚ), (-6578295/8388608:ℚ)]

private def mixed_011011 : ℚ := (-139471/1048576:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt64 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw312,pw99,pw297] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw313 := cornerPower qLo qHi (27760241/33554432:ℚ) (7404834083000,7404834083018) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (10983025/33554432:ℚ) (1703134458625,1703134458648) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (22571407/33554432:ℚ) (5334372145560,5334372145586) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (5794191/33554432:ℚ) (618099829907,618099829921) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw81,pw3,![pw313,pw314,pw315,pw316]⟩

private def gap42Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw317 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_01110 : Fin 3 → ℚ := ![(803127/4194304:ℚ), (374153/4194304:ℚ), (-5806925/8388608:ℚ)]

private def mixed_01110 : ℚ := (-219945/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 0 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt61 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw317,pw160,pw250] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw318 := cornerPower qLo qHi (10682965/8388608:ℚ) (14669796264272,14669796264312) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (2294357/8388608:ℚ) (1281209935338,1281209935358) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (6094251/8388608:ℚ) (6026365197856,6026365197880) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw81,pw0,![pw318,pw319,pw320,pw319]⟩

private def pw321 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_01111 : Fin 3 → ℚ := ![(1994297/8388608:ℚ), (218933/2097152:ℚ), (-6583011/8388608:ℚ)]

private def mixed_01111 : ℚ := (-141829/1048576:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 0 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw321,pw297,pw17,pw229] (by decide +kernel) (gx:=gap42Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw322 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw322,pw322,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (3998419/2097152:ℚ) (27809875480269,27809875480463) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (195885/2097152:ℚ) (233387222962,233387222970) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw324,pw325,pw325,pw325]⟩

private def gap44Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw326 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw327 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_1 : Fin 3 → ℚ := ![(3289089/33554432:ℚ), (-90467/16777216:ℚ), (-21643945/33554432:ℚ)]

private def mixed_1 : ℚ := (-4375161/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw100,pw32,pw327] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)], ![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)], ![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(21513889239173/48000000000000:ℚ), (39787303736599/96000000000000:ℚ), (2636983557011/19200000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitZeroBox010111Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox001Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(13/60:ℚ), (139/400:ℚ), (523/1200:ℚ), (0:ℚ)],![(523/1200:ℚ), (139/400:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (13761/40000:ℚ), (17259/40000:ℚ), (1/100:ℚ)],![(17921480809/41943040000:ℚ), (7328456793/20971520000:ℚ), (1872929121/8388608000:ℚ)]⟩,
  ⟨![(73/400:ℚ), (229/600:ℚ), (523/1200:ℚ), (0:ℚ)],![(523/1200:ℚ), (229/600:ℚ), (73/400:ℚ)]⟩,
  ⟨![(7227/40000:ℚ), (7557/20000:ℚ), (17259/40000:ℚ), (1/100:ℚ)],![(17921277959/41943040000:ℚ), (16075747089/41943040000:ℚ), (993251869/5242880000:ℚ)]⟩,
  ⟨![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19331184387/41943040000:ℚ), (13249104283/41943040000:ℚ), (936275133/4194304000:ℚ)]⟩,
  ⟨![(89/600:ℚ), (229/600:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ)]⟩,
  ⟨![(2937/20000:ℚ), (7557/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19316814437/41943040000:ℚ), (8047348407/20971520000:ℚ), (6531528749/41943040000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (20451065/33554432:ℚ) (4562251608491,4562251608518) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (46657799/33554432:ℚ) (16862656205236,16862656205298) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1918907/8388608:ℚ) (965197094613,965197094632) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (10664005/8388608:ℚ) (14628551953697,14628551953738) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (6113211/8388608:ℚ) (6056108368934,6056108368958) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (14884841/33554432:ℚ) (2757396475044,2757396475071) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (35446807/33554432:ℚ) (10908505740312,10908505740322) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (31662057/33554432:ℚ) (9120987962273,9120987962282) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1295517/16777216:ℚ) (172616781098,172616781106) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15481699/16777216:ℚ) (8804055783824,8804055783835) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (9684125/16777216:ℚ) (4185367784983,4185367785010) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(2471479/16777216:ℚ), (946411/2097152:ℚ), (-3423569/8388608:ℚ)]

private def mixed_0000 : ℚ := (240815/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (811211/16777216:ℚ) (82195003952,82195003958) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17588427/16777216:ℚ) (10777126780630,10777126780638) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15966005/16777216:ℚ) (9244551488769,9244551488777) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (13673/65536:ℚ) (834159264197,834159264214) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (46441/65536:ℚ) (5793271684860,5793271684885) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (51863/65536:ℚ) (6901324873145,6901324873165) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (19095/65536:ℚ) (1416305880937,1416305880959) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(2199243/8388608:ℚ), (1505227/4194304:ℚ), (-748281/4194304:ℚ)]

private def mixed_0001 : ℚ := (-36695/524288:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw18,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def pw30 := cornerPower qLo qHi (9766033/33554432:ℚ) (1413871205125,1413871205147) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (23788399/33554432:ℚ) (5797368256829,5797368256853) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (43320465/33554432:ℚ) (14991353337788,14991353337832) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw30,pw31,pw30,pw32]⟩

private def pw33 := cornerPower qLo qHi (13449369/33554432:ℚ) (2347976991577,2347976991603) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (20105063/33554432:ℚ) (4440520537857,4440520537885) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw33,pw33,pw34,pw34]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_001 : Fin 3 → ℚ := ![(3327847/16777216:ℚ), (1939815/8388608:ℚ), (-3219093/8388608:ℚ)]

private def mixed_001 : ℚ := (-1329985/8388608:ℚ)

private def form_001 : CornerBilinear := cornerBilinearOf 0 shift_001 mixed_001

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001) (cross:=mixed_001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001) (ps:=profiles) box_001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw37,pw38] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half false false

private def box_0100000 : RayRectangle := box_010000.half true false

private def box_01000000 : RayRectangle := box_0100000.half true false

private def pw39 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (89467/1048576:ℚ) (202197079521,202197079530) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (1072507/1048576:ℚ) (10364133167926,10364133167932) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (1024645/1048576:ℚ) (9640696085056,9640696085061) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw39,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (2075785/16777216:ℚ) (364407286520,364407286531) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (14658697/16777216:ℚ) (8073880579457,8073880579472) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (14701431/16777216:ℚ) (8111218445196,8111218445210) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2118519/16777216:ℚ) (376369100376,376369100387) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw19,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (5547503/33554432:ℚ) (576913023786,576913023800) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (28616175/33554432:ℚ) (7769952674178,7769952674194) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (30104081/33554432:ℚ) (8419947944195,8419947944207) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (2841105/33554432:ℚ) (199757905965,199757905974) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw43,pw39,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw53.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw53 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01000000 : Fin 3 → ℚ := ![(2519101/8388608:ℚ), (416289/1048576:ℚ), (-406795/524288:ℚ)]

private def mixed_01000000 : ℚ := (-155411/262144:ℚ)

private def form_01000000 : CornerBilinear := cornerBilinearOf 0 shift_01000000 mixed_01000000

private theorem check_01000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000000) (cross:=mixed_01000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000000) (ps:=profiles) box_01000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw36,pw55,pw56] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_01000001 : RayRectangle := box_0100000.half true true

private def box_010000010 : RayRectangle := box_01000001.half false false

private def box_0100000100 : RayRectangle := box_010000010.half false false

private theorem check_0100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000100 :=
  adaptiveCornerCheck_omitted (r:=box_0100000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100000101 : RayRectangle := box_010000010.half false true

private def pw57 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (434239/4194304:ℚ) (274739544814,274739544823) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (4104255/4194304:ℚ) (9661861931608,9661861931614) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4022209/4194304:ℚ) (9357528909330,9357528909337) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (172095/4194304:ℚ) (63361979852,63361979857) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw57,pw39,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (4848755/33554432:ℚ) (466060027871,466060027884) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (32111731/33554432:ℚ) (9327153606233,9327153606241) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (32899981/33554432:ℚ) (9692634658381,9692634658386) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2751603/33554432:ℚ) (189876231842,189876231850) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw57,pw52,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1027031/8388608:ℚ) (358381548993,358381549004) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (7842775/8388608:ℚ) (8988498840408,8988498840417) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (7885865/8388608:ℚ) (9066897692024,9066897692033) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (21545/8388608:ℚ) (784156674,784156677) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw66,pw39,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (689715/4194304:ℚ) (572011656643,572011656657) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (3835443/4194304:ℚ) (8678269393365,8678269393376) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (4028877/4194304:ℚ) (9382128144569,9382128144576) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (165427/4194304:ℚ) (59515191667,59515191672) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw66,pw52,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw75.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw76.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0100000101 : Fin 3 → ℚ := ![(2843131/8388608:ℚ), (449117/1048576:ℚ), (-423781/524288:ℚ)]

private def mixed_0100000101 : ℚ := (-34753/65536:ℚ)

private def form_0100000101 : CornerBilinear := cornerBilinearOf 0 shift_0100000101 mixed_0100000101

private theorem check_0100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100000101) (cross:=mixed_0100000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100000101) (ps:=profiles) box_0100000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw55,pw55,pw77] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000010 :=
  adaptiveCornerCheck_split box_010000010 false check_0100000100 check_0100000101

private def box_010000011 : RayRectangle := box_01000001.half false true

private def pw78 := cornerPower qLo qHi (6982091/33554432:ℚ) (830670930744,830670930760) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (27953611/33554432:ℚ) (7486752819632,7486752819649) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (30766645/33554432:ℚ) (8715551170304,8715551170315) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1406517/33554432:ℚ) (65546255010,65546255015) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw43,pw52,![pw78,pw79,pw80,pw81]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_010000011 : Fin 3 → ℚ := ![(4177979/16777216:ℚ), (682765/2097152:ℚ), (-133991/262144:ℚ)]

private def mixed_010000011 : ℚ := (-781/4096:ℚ)

private def form_010000011 : CornerBilinear := cornerBilinearOf 0 shift_010000011 mixed_010000011

private theorem check_010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010000011) (cross:=mixed_010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010000011) (ps:=profiles) box_010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt10 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw83,pw18,pw77] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_01000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000001 :=
  adaptiveCornerCheck_split box_01000001 false check_010000010 check_010000011

private theorem check_0100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_split box_0100000 true check_01000000 check_01000001

private def box_0100001 : RayRectangle := box_010000.half true true

private def box_01000010 : RayRectangle := box_0100001.half false false

private def box_010000100 : RayRectangle := box_01000010.half true false

private theorem check_010000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100 :=
  adaptiveCornerCheck_omitted (r:=box_010000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010000101 : RayRectangle := box_01000010.half true true

private theorem check_010000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000101 :=
  adaptiveCornerCheck_omitted (r:=box_010000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010 :=
  adaptiveCornerCheck_split box_01000010 true check_010000100 check_010000101

private def box_01000011 : RayRectangle := box_0100001.half false true

private def box_010000110 : RayRectangle := box_01000011.half true false

private def pw84 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (872075/4194304:ℚ) (829635755149,829635755165) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (3755659/4194304:ℚ) (8393892496578,8393892496591) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (4108661/4194304:ℚ) (9678306644502,9678306644508) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (347787/4194304:ℚ) (193244103810,193244103819) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw66,pw84,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (2102315/8388608:ℚ) (1115449826861,1115449826880) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (6820907/8388608:ℚ) (7204347461641,7204347461660) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (7859157/8388608:ℚ) (9018274986891,9018274986900) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (5163/8388608:ℚ) (81474512,81474515) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw43,pw84,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw93.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_010000110 : Fin 3 → ℚ := ![(3482705/16777216:ℚ), (569359/2097152:ℚ), (-188327/1048576:ℚ)]

private def mixed_010000110 : ℚ := (31711/131072:ℚ)

private def form_010000110 : CornerBilinear := cornerBilinearOf 0 shift_010000110 mixed_010000110

private theorem check_010000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010000110) (cross:=mixed_010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010000110) (ps:=profiles) box_010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw83,pw55,pw77] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_010000111 : RayRectangle := box_01000011.half true true

private def box_0100001110 : RayRectangle := box_010000111.half false false

private def pw95 := cornerPower qLo qHi (8474097/33554432:ℚ) (1129111736007,1129111736027) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (29445617/33554432:ℚ) (8129920400872,8129920400886) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33468943/33554432:ℚ) (9959648890879,9959648890882) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4279793/33554432:ℚ) (382406300875,382406300887) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw66,pw13,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (7688727/33554432:ℚ) (967809110955,967809110973) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (28660247/33554432:ℚ) (7788927774682,7788927774698) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32157161/33554432:ℚ) (9348076742020,9348076742028) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1397271/33554432:ℚ) (64864639910,64864639915) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw99,pw84,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (9208003/33554432:ℚ) (1287981788788,1287981788809) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (28082371/33554432:ℚ) (7541484636512,7541484636529) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (32735037/33554432:ℚ) (9615727994975,9615727994981) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (2916547/33554432:ℚ) (208230113823,208230113831) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw99,pw13,![pw104,pw105,pw106,pw107]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw37.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw54.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0100001110 : Fin 3 → ℚ := ![(5238047/16777216:ℚ), (200893/524288:ℚ), (-753827/1048576:ℚ)]

private def mixed_0100001110 : ℚ := (-21779/65536:ℚ)

private def form_0100001110 : CornerBilinear := cornerBilinearOf 0 shift_0100001110 mixed_0100001110

private theorem check_0100001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001110) (cross:=mixed_0100001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001110) (ps:=profiles) box_0100001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw108,pw55,pw56] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0100001111 : RayRectangle := box_010000111.half false true

private def pw109 := cornerPower qLo qHi (2488881/8388608:ℚ) (1457598274975,1457598274997) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (6683185/8388608:ℚ) (6975157690102,6975157690122) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (7996879/8388608:ℚ) (9270033822619,9270033822627) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (391729/8388608:ℚ) (77782837288,77782837293) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw109,pw110,pw111,pw112]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_0100001111 : Fin 3 → ℚ := ![(333245/1048576:ℚ), (409007/1048576:ℚ), (-102693/131072:ℚ)]

private def mixed_0100001111 : ℚ := (-6747/16384:ℚ)

private def form_0100001111 : CornerBilinear := cornerBilinearOf 0 shift_0100001111 mixed_0100001111

private theorem check_0100001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001111) (cross:=mixed_0100001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001111) (ps:=profiles) box_0100001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw75,pw55,pw77] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_010000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000111 :=
  adaptiveCornerCheck_split box_010000111 false check_0100001110 check_0100001111

private theorem check_01000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000011 :=
  adaptiveCornerCheck_split box_01000011 true check_010000110 check_010000111

private theorem check_0100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_split box_0100001 false check_01000010 check_01000011

private theorem check_010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 true check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half false true

private def box_0100010 : RayRectangle := box_010001.half true false

private def pw114 := cornerPower qLo qHi (628785/2097152:ℚ) (1482047609393,1482047609415) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1415217/2097152:ℚ) (5361391392869,5361391392894) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1730511/2097152:ℚ) (7374389818293,7374389818311) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (419791/2097152:ℚ) (781178517789,781178517805) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw52,![pw114,pw115,pw116,pw117]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw39.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw39 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0100010 : Fin 3 → ℚ := ![(1019657/4194304:ℚ), (672649/2097152:ℚ), (-710879/1048576:ℚ)]

private def mixed_0100010 : ℚ := (-229463/524288:ℚ)

private def form_0100010 : CornerBilinear := cornerBilinearOf 0 shift_0100010 mixed_0100010

private theorem check_0100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100010) (cross:=mixed_0100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100010) (ps:=profiles) box_0100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt5 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw75,pw83,pw113] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0100011 : RayRectangle := box_010001.half true true

private def pw118 := cornerPower qLo qHi (13209877/33554432:ℚ) (2282055277309,2282055277335) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (21598485/33554432:ℚ) (4974558125019,4974558125046) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (28733163/33554432:ℚ) (7820359086531,7820359086547) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3567339/33554432:ℚ) (286542317430,286542317440) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw118,pw119,pw120,pw121]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw93.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_0100011 : Fin 3 → ℚ := ![(4060803/16777216:ℚ), (1291719/4194304:ℚ), (-1403933/2097152:ℚ)]

private def mixed_0100011 : ℚ := (-43971/131072:ℚ)

private def form_0100011 : CornerBilinear := cornerBilinearOf 0 shift_0100011 mixed_0100011

private theorem check_0100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100011) (cross:=mixed_0100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100011) (ps:=profiles) box_0100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw123,pw18,pw82] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_split box_010001 true check_0100010 check_0100011

private theorem check_01000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 false check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half false false

private def box_0100100 : RayRectangle := box_010010.half false false

private def box_01001000 : RayRectangle := box_0100100.half true false

private theorem check_01001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000 :=
  adaptiveCornerCheck_omitted (r:=box_01001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001001 : RayRectangle := box_0100100.half true true

private theorem check_01001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001001 :=
  adaptiveCornerCheck_omitted (r:=box_01001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100 :=
  adaptiveCornerCheck_split box_0100100 true check_01001000 check_01001001

private def box_0100101 : RayRectangle := box_010010.half false true

private def box_01001010 : RayRectangle := box_0100101.half true false

private def box_010010100 : RayRectangle := box_01001010.half false false

private theorem check_010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100 :=
  adaptiveCornerCheck_omitted (r:=box_010010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010101 : RayRectangle := box_01001010.half false true

private def box_0100101010 : RayRectangle := box_010010101.half true false

private def pw124 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2689005/8388608:ℚ) (1647679498153,1647679498176) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (6883309/8388608:ℚ) (7309091447442,7309091447460) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8321043/8388608:ℚ) (9872642235155,9872642235159) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1116141/8388608:ℚ) (408901844025,408901844037) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw99,pw124,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (5760853/16777216:ℚ) (1837417891718,1837417891742) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (13100885/16777216:ℚ) (6756853435156,6756853435177) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (16259243/16777216:ℚ) (9515102821656,9515102821662) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1566549/16777216:ℚ) (233261892576,233261892585) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw43,pw124,![pw129,pw130,pw131,pw132]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw27.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0100101010 : Fin 3 → ℚ := ![(623511/2097152:ℚ), (373715/1048576:ℚ), (-367793/524288:ℚ)]

private def mixed_0100101010 : ℚ := (-18165/65536:ℚ)

private def form_0100101010 : CornerBilinear := cornerBilinearOf 0 shift_0100101010 mixed_0100101010

private theorem check_0100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100101010) (cross:=mixed_0100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100101010) (ps:=profiles) box_0100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw123,pw55,pw56] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0100101011 : RayRectangle := box_010010101.half true true

private theorem check_0100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101011 :=
  adaptiveCornerCheck_omitted (r:=box_0100101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010101 :=
  adaptiveCornerCheck_split box_010010101 true check_0100101010 check_0100101011

private theorem check_01001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010 :=
  adaptiveCornerCheck_split box_01001010 false check_010010100 check_010010101

private def box_01001011 : RayRectangle := box_0100101.half true true

private theorem check_01001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011 :=
  adaptiveCornerCheck_omitted (r:=box_01001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101 :=
  adaptiveCornerCheck_split box_0100101 true check_01001010 check_01001011

private theorem check_010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_split box_010010 false check_0100100 check_0100101

private def box_010011 : RayRectangle := box_01001.half false true

private def box_0100110 : RayRectangle := box_010011.half false false

private def box_01001100 : RayRectangle := box_0100110.half true false

private def pw134 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (819401/2097152:ℚ) (2254882079497,2254882079522) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1605833/2097152:ℚ) (6550222333520,6550222333542) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (2064183/2097152:ℚ) (9751978713593,9751978713598) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (295113/2097152:ℚ) (446868817591,446868817603) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw43,pw134,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (11554803/33554432:ℚ) (1845790549853,1845790549877) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (24137715/33554432:ℚ) (5932874916588,5932874916612) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (30388237/33554432:ℚ) (8546263149346,8546263149358) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1028109/33554432:ℚ) (39886438088,39886438093) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw139,pw13,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (919423/2097152:ℚ) (2706461632917,2706461632944) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1443711/2097152:ℚ) (5533487020813,5533487020838) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1964161/2097152:ℚ) (9013704964063,9013704964073) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (132991/2097152:ℚ) (126333864162,126333864168) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw139,pw134,![pw144,pw145,pw146,pw147]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw15.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01001100 : Fin 3 → ℚ := ![(1774339/8388608:ℚ), (500019/2097152:ℚ), (-532089/1048576:ℚ)]

private def mixed_01001100 : ℚ := (-1073/262144:ℚ)

private def form_01001100 : CornerBilinear := cornerBilinearOf 0 shift_01001100 mixed_01001100

private theorem check_01001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001100) (cross:=mixed_01001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001100) (ps:=profiles) box_01001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw37,pw55,pw56] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01001101 : RayRectangle := box_0100110.half true true

private def box_010011010 : RayRectangle := box_01001101.half false false

private theorem check_010011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011010 :=
  adaptiveCornerCheck_omitted (r:=box_010011010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010011011 : RayRectangle := box_01001101.half false true

private def pw148 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (13904527/33554432:ℚ) (2475160565051,2475160565077) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (24390287/33554432:ℚ) (6031570662319,6031570662342) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (32232817/33554432:ℚ) (9382959079787,9382959079794) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3418767/33554432:ℚ) (267859330644,267859330654) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw148,pw134,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (8583181/16777216:ℚ) (3456705569013,3456705569040) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (11728909/16777216:ℚ) (5670196600260,5670196600284) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (16582643/16777216:ℚ) (9816809207401,9816809207405) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3340301/16777216:ℚ) (774542817727,774542817743) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw148,pw3,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (4499985/8388608:ℚ) (3726500558354,3726500558382) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (5548561/8388608:ℚ) (5193786796745,5193786796771) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (8082927/8388608:ℚ) (9428626522162,9428626522169) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1354257/8388608:ℚ) (555555476728,555555476742) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw139,pw3,![pw157,pw158,pw159,pw160]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw15.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw161.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_010011011 : Fin 3 → ℚ := ![(293229/1048576:ℚ), (162173/524288:ℚ), (-732695/1048576:ℚ)]

private def mixed_010011011 : ℚ := (-27337/131072:ℚ)

private def form_010011011 : CornerBilinear := cornerBilinearOf 0 shift_010011011 mixed_010011011

private theorem check_010011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011011) (cross:=mixed_010011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011011) (ps:=profiles) box_010011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw17,pw55,pw82] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_01001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001101 :=
  adaptiveCornerCheck_split box_01001101 false check_010011010 check_010011011

private theorem check_0100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100110 :=
  adaptiveCornerCheck_split box_0100110 true check_01001100 check_01001101

private def box_0100111 : RayRectangle := box_010011.half false true

private def pw163 := cornerPower qLo qHi (9851245/16777216:ℚ) (4300421863811,4300421863838) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (15314579/16777216:ℚ) (8653902034576,8653902034588) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1462637/16777216:ℚ) (209218526448,209218526457) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw163,pw163,pw164,pw165]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100111 : Fin 3 → ℚ := ![(453695/2097152:ℚ), (244777/1048576:ℚ), (-2488213/4194304:ℚ)]

private def mixed_0100111 : ℚ := (-11869/131072:ℚ)

private def form_0100111 : CornerBilinear := cornerBilinearOf 0 shift_0100111 mixed_0100111

private theorem check_0100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100111) (cross:=mixed_0100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100111) (ps:=profiles) box_0100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt31 pt23 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw17,pw18,pw54] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_split box_010011 false check_0100110 check_0100111

private theorem check_01001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 false check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private def box_01010000 : RayRectangle := box_0101000.half true false

private theorem check_01010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010000 :=
  adaptiveCornerCheck_omitted (r:=box_01010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010001 : RayRectangle := box_0101000.half true true

private theorem check_01010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010001 :=
  adaptiveCornerCheck_omitted (r:=box_01010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_split box_0101000 true check_01010000 check_01010001

private def box_0101001 : RayRectangle := box_010100.half false true

private theorem check_0101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_omitted (r:=box_0101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_omitted (r:=box_01010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def pw166 := cornerPower qLo qHi (26888197/33554432:ℚ) (7039556416438,7039556416458) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (31082501/33554432:ℚ) (8857791610201,8857791610211) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (36026363/33554432:ℚ) (11192539375195,11192539375206) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw166,pw167,pw168,pw166]⟩

private def pw169 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw169,pw169,pw170,pw169]⟩

private def pw171 := cornerPower qLo qHi (14119057/16777216:ℚ) (7607882477442,7607882477459) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (17338223/16777216:ℚ) (10535149323701,10535149323708) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (12021905/16777216:ℚ) (5896333781889,5896333781913) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw171,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (31799109/33554432:ℚ) (9183643040905,9183643040913) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (27604805/33554432:ℚ) (7339227059350,7339227059368) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (35309755/33554432:ℚ) (10841732746532,10841732746541) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw174,pw175,pw176,pw175]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw75.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw75.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw177 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_01010101 : Fin 3 → ℚ := ![(20114961/16777216:ℚ), (1523497/1048576:ℚ), (-1881801/1048576:ℚ)]

private def mixed_01010101 : ℚ := (-328537/262144:ℚ)

private def form_01010101 : CornerBilinear := cornerBilinearOf 0 shift_01010101 mixed_01010101

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101) (cross:=mixed_01010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101) (ps:=profiles) box_01010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw83,pw177,pw108] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_omitted (r:=box_0101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private theorem check_0101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_omitted (r:=box_0101100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101101 : RayRectangle := box_010110.half false true

private def box_01011010 : RayRectangle := box_0101101.half true false

private def pw178 := cornerPower qLo qHi (5336091/8388608:ℚ) (4882111464764,4882111464790) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (8295397/8388608:ℚ) (9824458282271,9824458282275) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2190363/8388608:ℚ) (1190395802225,1190395802245) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw139,pw139,![pw178,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (2867731/4194304:ℚ) (5473796211263,5473796211288) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2343443/4194304:ℚ) (3974776803061,3974776803089) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (3948013/4194304:ℚ) (9085421421521,9085421421530) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (770579/4194304:ℚ) (681893982856,681893982872) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw139,![pw181,pw182,pw183,pw184]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_01011010 : Fin 3 → ℚ := ![(770451/8388608:ℚ), (-12831/1048576:ℚ), (-360971/1048576:ℚ)]

private def mixed_01011010 : ℚ := (52533/131072:ℚ)

private def form_01011010 : CornerBilinear := cornerBilinearOf 0 shift_01011010 mixed_01011010

private theorem check_01011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010) (cross:=mixed_01011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010) (ps:=profiles) box_01011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt37 pt32 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw185,pw185,pw55,pw94] (by decide +kernel) (gx:=gap20Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01011011 : RayRectangle := box_0101101.half true true

private theorem check_01011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011011 :=
  adaptiveCornerCheck_omitted (r:=box_01011011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_split box_0101101 true check_01011010 check_01011011

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_omitted (r:=box_010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw186 := cornerPower qLo qHi (10102179/33554432:ℚ) (1491776772613,1491776772635) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (18490787/33554432:ℚ) (3888843167313,3888843167340) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (23452253/33554432:ℚ) (5668064711554,5668064711579) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (15063645/33554432:ℚ) (2810079646345,2810079646372) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (16627553/33554432:ℚ) (3286327010664,3286327010692) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (25315487/33554432:ℚ) (6398206819191,6398206819213) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (8538271/33554432:ℚ) (1142694290794,1142694290814) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw190,pw190,pw191,pw192]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw193 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(1786717/8388608:ℚ), (1092701/4194304:ℚ), (-2647143/4194304:ℚ)]

private def mixed_011000 : ℚ := (-316073/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 0 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt23 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw193,pw75,pw35] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw194 := cornerPower qLo qHi (5763717/8388608:ℚ) (5516597752489,5516597752514) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (3666565/8388608:ℚ) (2693494649512,2693494649538) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (6819195/8388608:ℚ) (7201481678061,7201481678080) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (527739/8388608:ℚ) (124747247160,124747247167) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(773501/4194304:ℚ), (355665/2097152:ℚ), (-2167713/4194304:ℚ)]

private def mixed_011001 : ℚ := (32649/524288:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 0 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt32 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw185,pw198,pw83,pw94] (by decide +kernel) (gx:=gap25Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def pw199 := cornerPower qLo qHi (3332493/4194304:ℚ) (6945076785065,6945076785085) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1235341/4194304:ℚ) (1440741694292,1440741694314) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2958963/4194304:ℚ) (5752357851333,5752357851358) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (861811/4194304:ℚ) (814212742551,814212742568) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw199,pw200,pw201,pw202]⟩

private def gap27Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101 : Fin 3 → ℚ := ![(3327847/16777216:ℚ), (423557/2097152:ℚ), (-4821967/8388608:ℚ)]

private def mixed_01101 : ℚ := (-128943/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt7 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw162,pw123,pw15] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def pw203 := cornerPower qLo qHi (3278387/4194304:ℚ) (6767207770022,6767207770042) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (2229811/4194304:ℚ) (3673662081349,3673662081377) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (4061645/4194304:ℚ) (9503360071722,9503360071728) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1181235/4194304:ℚ) (1342016124426,1342016124447) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (29688025/33554432:ℚ) (8236255058381,8236255058395) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (12910809/33554432:ℚ) (2200711964801,2200711964826) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (29032231/33554432:ℚ) (7949763893938,7949763893953) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (4522201/33554432:ℚ) (417300199145,417300199157) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw43,![pw207,pw208,pw209,pw210]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100 : Fin 3 → ℚ := ![(1926693/8388608:ℚ), (264757/1048576:ℚ), (-636851/1048576:ℚ)]

private def mixed_011100 : ℚ := (-108551/1048576:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 0 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw29,pw18,pw113] (by decide +kernel) (gx:=gap25Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_011101 : RayRectangle := box_01110.half true true

private def box_0111010 : RayRectangle := box_011101.half false false

private theorem check_0111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111010 :=
  adaptiveCornerCheck_omitted (r:=box_0111010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0111011 : RayRectangle := box_011101.half false true

private theorem check_0111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111011 :=
  adaptiveCornerCheck_omitted (r:=box_0111011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_split box_011101 false check_0111010 check_0111011

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private def pw211 := cornerPower qLo qHi (4569963/4194304:ℚ) (11456296846465,11456296846478) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1424235/4194304:ℚ) (1805213460513,1805213460536) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (3818645/4194304:ℚ) (8618105331557,8618105331569) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw211,pw212,pw213,pw212]⟩

private def pw214 := cornerPower qLo qHi (40515745/33554432:ℚ) (13482397296802,13482397296832) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (6961313/33554432:ℚ) (826756326044,826756326061) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (26593119/33554432:ℚ) (6917505490479,6917505490499) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw214,pw215,pw216,pw215]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw217 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw218 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_01111 : Fin 3 → ℚ := ![(3973073/16777216:ℚ), (940193/4194304:ℚ), (-5467193/8388608:ℚ)]

private def mixed_01111 : ℚ := (-350965/2097152:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 0 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw217,pw218,pw83,pw133] (by decide +kernel) (gx:=gap27Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def pw219 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw219,pw219,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (7616005/8388608:ℚ) (8580067927496,8580067927507) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (772603/8388608:ℚ) (228244975409,228244975418) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (9161211/8388608:ℚ) (11498611407424,11498611407438) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw221,pw222,pw222,pw223]⟩

private def gap31Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw224 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_10 : Fin 3 → ℚ := ![(3327847/16777216:ℚ), (-237435/16777216:ℚ), (-3219093/8388608:ℚ)]

private def mixed_10 : ℚ := (-7222613/16777216:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 0 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw193,pw15,pw224] (by decide +kernel) (gx:=gap31Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half true true

private def pw225 := cornerPower qLo qHi (60396989/33554432:ℚ) (25385521003254,25385521003416) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (6711875/33554432:ℚ) (780297378663,780297378679) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw225,pw226,pw226,pw226]⟩

private def pw227 := cornerPower (2-qHi) (2-qLo) (16/29:ℚ) (7812768185249,7812768185302) (by decide +kernel)

private def pw228 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_11 : Fin 3 → ℚ := ![(3327847/16777216:ℚ), (-237435/16777216:ℚ), (-1286145/2097152:ℚ)]

private def mixed_11 : ℚ := (-2866593/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 0 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt46 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw122,pw37,pw228] (by decide +kernel) (gx:=gap31Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(13/60:ℚ), (139/400:ℚ), (523/1200:ℚ), (0:ℚ)], ![(429/2000:ℚ), (13761/40000:ℚ), (17259/40000:ℚ), (1/100:ℚ)], ![(73/400:ℚ), (229/600:ℚ), (523/1200:ℚ), (0:ℚ)], ![(7227/40000:ℚ), (7557/20000:ℚ), (17259/40000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(89/600:ℚ), (229/600:ℚ), (47/100:ℚ), (0:ℚ)], ![(2937/20000:ℚ), (7557/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(523/1200:ℚ), (139/400:ℚ), (13/60:ℚ)], ![(17921480809/41943040000:ℚ), (7328456793/20971520000:ℚ), (1872929121/8388608000:ℚ)], ![(523/1200:ℚ), (229/600:ℚ), (73/400:ℚ)], ![(17921277959/41943040000:ℚ), (16075747089/41943040000:ℚ), (993251869/5242880000:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)], ![(19331184387/41943040000:ℚ), (13249104283/41943040000:ℚ), (936275133/4194304000:ℚ)], ![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ)], ![(19316814437/41943040000:ℚ), (8047348407/20971520000:ℚ), (6531528749/41943040000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitZeroBox001Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)], ![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)], ![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(21513889239173/48000000000000:ℚ), (39787303736599/96000000000000:ℚ), (2636983557011/19200000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(13/60:ℚ), (139/400:ℚ), (523/1200:ℚ), (0:ℚ)], ![(429/2000:ℚ), (13761/40000:ℚ), (17259/40000:ℚ), (1/100:ℚ)], ![(73/400:ℚ), (229/600:ℚ), (523/1200:ℚ), (0:ℚ)], ![(7227/40000:ℚ), (7557/20000:ℚ), (17259/40000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(89/600:ℚ), (229/600:ℚ), (47/100:ℚ), (0:ℚ)], ![(2937/20000:ℚ), (7557/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(523/1200:ℚ), (139/400:ℚ), (13/60:ℚ)], ![(17921480809/41943040000:ℚ), (7328456793/20971520000:ℚ), (1872929121/8388608000:ℚ)], ![(523/1200:ℚ), (229/600:ℚ), (73/400:ℚ)], ![(17921277959/41943040000:ℚ), (16075747089/41943040000:ℚ), (993251869/5242880000:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)], ![(19331184387/41943040000:ℚ), (13249104283/41943040000:ℚ), (936275133/4194304000:ℚ)], ![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ)], ![(19316814437/41943040000:ℚ), (8047348407/20971520000:ℚ), (6531528749/41943040000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010111Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox001Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

