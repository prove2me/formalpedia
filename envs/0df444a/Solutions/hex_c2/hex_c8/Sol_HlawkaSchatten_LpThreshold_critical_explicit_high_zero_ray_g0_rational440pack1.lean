-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:33:09.932502+00:00
-- url     : https://prove2.me/submissions/35e71bb8-db37-4bae-a762-de79d4455799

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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG0RationalPack440Bin1P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def box_110000000010010011 : RayRectangle := ⟨⟨(9/256:ℚ),(5/128:ℚ)⟩,⟨(3/256:ℚ),(1/64:ℚ)⟩⟩

private def box_1100000000100100110 : RayRectangle := box_110000000010010011.half true false

private def box_11000000001001001100 : RayRectangle := box_1100000000100100110.half false false

private def box_110000000010010011000 : RayRectangle := box_11000000001001001100.half true false

private def box_1100000000100100110000 : RayRectangle := box_110000000010010011000.half false false

private def pw0 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33520671/33554432:ℚ) (9984057495057,9984057495060) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (426977/33554432:ℚ) (9907146817,9907146821) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1213409/33554432:ℚ) (51867094091,51867094096) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (31947807/33554432:ℚ) (9251801121892,9251801121899) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33538413/33554432:ℚ) (9992434391709,9992434391712) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (442003/33554432:ℚ) (10465401671,10465401674) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1195667/33554432:ℚ) (50670239984,50670239989) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (31932781/33554432:ℚ) (9244905271007,9244905271015) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (37/1024:ℚ) (51799835314,51799835319) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (33534795/33554432:ℚ) (9990725940235,9990725940238) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (412853/33554432:ℚ) (9392772934,9392772937) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1232053/33554432:ℚ) (53135873191,53135873195) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (31929163/33554432:ℚ) (9243245153289,9243245153297) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (16776349/16777216:ℚ) (9999180947709,9999180947712) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (213859/16777216:ℚ) (9934411575,9934411579) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (607075/16777216:ℚ) (51917305160,51917305164) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (15957149/16777216:ℚ) (9236425509387,9236425509395) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (37/1024:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((37/1024:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_1100000000100100110000 : Fin 3 → ℚ := ![(131/512:ℚ), (2219/8192:ℚ), (-16091639/16777216:ℚ)]

private def mixed_1100000000100100110000 : ℚ := (-161/16:ℚ)

private def form_1100000000100100110000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110000 mixed_1100000000100100110000

private theorem check_1100000000100100110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110000) (cross:=mixed_1100000000100100110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110000) (ps:=profiles) box_1100000000100100110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001 : RayRectangle := box_110000000010010011000.half false true

private def box_11000000001001001100010 : RayRectangle := box_1100000000100100110001.half true false

private def box_110000000010010011000100 : RayRectangle := box_11000000001001001100010.half false false

private def pw27 := cornerPower qLo qHi (25/2048:ℚ) (9275742631,9275742635) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (33543767/33554432:ℚ) (9994962795496,9994962795499) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (420265/33554432:ℚ) (9661444480,9661444484) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (1223081/33554432:ℚ) (52523889619,52523889624) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (31921751/33554432:ℚ) (9239844503955,9239844503963) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw11,pw27,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (75/2048:ℚ) (52913682503,52913682507) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (33541797/33554432:ℚ) (9994032443901,9994032443904) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (405851/33554432:ℚ) (9141541087,9141541090) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1241435/33554432:ℚ) (53778617194,53778617199) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (31919781/33554432:ℚ) (9238940739335,9238940739343) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw32,pw1,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (16775405/16777216:ℚ) (9998289181907,9998289181910) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (206611/16777216:ℚ) (9406082296,9406082299) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (616211/16777216:ℚ) (53161098809,53161098814) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (15956205/16777216:ℚ) (9235559481049,9235559481057) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw32,pw27,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (1024/37:ℚ) (39675722509463,39675722510870) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (75/2048:ℚ) pw42.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((75/2048:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (25/2048:ℚ) pw22.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((25/2048:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000100 : Fin 3 → ℚ := ![(1087/4096:ℚ), (1127/4096:ℚ), (-16096919/16777216:ℚ)]

private def mixed_110000000010010011000100 : ℚ := (-41/4:ℚ)

private def form_110000000010010011000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000100 mixed_110000000010010011000100

private theorem check_110000000010010011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000100) (cross:=mixed_110000000010010011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000100) (ps:=profiles) box_110000000010010011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_110000000010010011000101 : RayRectangle := box_11000000001001001100010.half false true

private def box_1100000000100100110001010 : RayRectangle := box_110000000010010011000101.half true false

private def pw43 := cornerPower qLo qHi (49/4096:ℚ) (8983433329,8983433332) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33546309/33554432:ℚ) (9996163326866,9996163326869) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (409531/33554432:ℚ) (9273266148,9273266151) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1236923/33554432:ℚ) (53469152161,53469152166) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (31916101/33554432:ℚ) (9237252576078,9237252576085) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw32,pw43,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (19/512:ℚ) (54036251293,54036251298) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (33548759/33554432:ℚ) (9997320458997,9997320459000) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (398889/33554432:ℚ) (8894245635,8894245638) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1250857/33554432:ℚ) (54426967493,54426967498) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (31910359/33554432:ℚ) (9234618718339,9234618718347) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw48,pw1,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (33553291/33554432:ℚ) (9999461047580,9999461047583) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (402549/33554432:ℚ) (9023939550,9023939554) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1246325/33554432:ℚ) (54114751840,54114751845) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31906699/33554432:ℚ) (9232940019515,9232940019523) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw48,pw43,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower (2-qHi) (2-qLo) (2048/75:ℚ) (39455301365572,39455301366966) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (75/2048:ℚ) (19/512:ℚ) pw57.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((75/2048:ℚ):ℝ) ((19/512:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(75/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (49/4096:ℚ) pw22.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((49/4096:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110001010 : Fin 3 → ℚ := ![(1095/4096:ℚ), (271/1024:ℚ), (-16097855/16777216:ℚ)]

private def mixed_1100000000100100110001010 : ℚ := (-10:ℚ)

private def form_1100000000100100110001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110001010 mixed_1100000000100100110001010

private theorem check_1100000000100100110001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110001010) (cross:=mixed_1100000000100100110001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110001010) (ps:=profiles) box_1100000000100100110001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001011 : RayRectangle := box_110000000010010011000101.half true true

private def box_11000000001001001100010110 : RayRectangle := box_1100000000100100110001011.half false false

private def box_110000000010010011000101100 : RayRectangle := box_11000000001001001100010110.half true false

private def pw59 := cornerPower qLo qHi (99/8192:ℚ) (9129156183,9129156187) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (33548561/33554432:ℚ) (9997226941993,9997226941996) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (411375/33554432:ℚ) (9339533111,9339533114) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1234671/33554432:ℚ) (53314940709,53314940714) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (31914257/33554432:ℚ) (9236406702309,9236406702317) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw32,pw59,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (151/4096:ℚ) (53473879707,53473879712) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (33549805/33554432:ℚ) (9997814498630,9997814498633) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (406035/33554432:ℚ) (9148110812,9148110815) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1241619/33554432:ℚ) (53791251206,53791251211) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (31911405/33554432:ℚ) (9235098498315,9235098498323) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw64,pw43,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (16776031/16777216:ℚ) (9998880540272,9998880540275) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (203937/16777216:ℚ) (9213868000,9213868003) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (619681/16777216:ℚ) (53636354270,53636354275) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (15954783/16777216:ℚ) (9234254990702,9234254990710) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw64,pw59,![pw69,pw70,pw71,pw72]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (75/2048:ℚ) (151/4096:ℚ) pw57.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((75/2048:ℚ):ℝ) ((151/4096:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(75/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (4096/49:ℚ) (62772595336631,62772595339597) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (49/4096:ℚ) (99/8192:ℚ) pw74.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((49/4096:ℚ):ℝ) ((99/8192:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(49/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000101100 : Fin 3 → ℚ := ![(545/2048:ℚ), (273/1024:ℚ), (-16097497/16777216:ℚ)]

private def mixed_110000000010010011000101100 : ℚ := (-10:ℚ)

private def form_110000000010010011000101100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000101100 mixed_110000000010010011000101100

private theorem check_110000000010010011000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000101100) (cross:=mixed_110000000010010011000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000101100) (ps:=profiles) box_110000000010010011000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_110000000010010011000101101 : RayRectangle := box_11000000001001001100010110.half true true

private def box_1100000000100100110001011010 : RayRectangle := box_110000000010010011000101101.half false false

private def pw75 := cornerPower qLo qHi (301/8192:ℚ) (53193508933,53193508938) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (4193789/4194304:ℚ) (9998053964676,9998053964679) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (51203/4194304:ℚ) (9276604074,9276604078) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (154627/4194304:ℚ) (53475524107,53475524112) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (3988989/4194304:ℚ) (9235331052722,9235331052730) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw75,pw59,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (8388141/8388608:ℚ) (9999117654041,9999117654044) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (102867/8388608:ℚ) (9342879820,9342879823) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (308691/8388608:ℚ) (53321305867,53321305872) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (7977517/8388608:ℚ) (9234485243901,9234485243909) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw75,pw27,![pw80,pw81,pw82,pw83]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (75/2048:ℚ) (301/8192:ℚ) pw57.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((75/2048:ℚ):ℝ) ((301/8192:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(75/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (8192/99:ℚ) (62508652263602,62508652266548) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (99/8192:ℚ) (25/2048:ℚ) pw84.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((99/8192:ℚ):ℝ) ((25/2048:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(99/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110001011010 : Fin 3 → ℚ := ![(297/1024:ℚ), (699/2048:ℚ), (-8056247/8388608:ℚ)]

private def mixed_1100000000100100110001011010 : ℚ := (-12:ℚ)

private def form_1100000000100100110001011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110001011010 mixed_1100000000100100110001011010

private theorem check_1100000000100100110001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110001011010) (cross:=mixed_1100000000100100110001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110001011010) (ps:=profiles) box_1100000000100100110001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt6 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001011011 : RayRectangle := box_110000000010010011000101101.half false true

private def box_11000000001001001100010110110 : RayRectangle := box_1100000000100100110001011011.half true false

private def pw85 := cornerPower qLo qHi (199/16384:ℚ) (9202341684,9202341687) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33551439/33554432:ℚ) (9998586276469,9998586276472) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (410545/33554432:ℚ) (9309684239,9309684242) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1235889/33554432:ℚ) (53398325959,53398325964) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31910991/33554432:ℚ) (9234908603419,9234908603427) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw75,pw85,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (16776595/16777216:ℚ) (9999413340652,9999413340655) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (204397/16777216:ℚ) (9246829663,9246829666) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (619117/16777216:ℚ) (53559001917,53559001922) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (15954323/16777216:ℚ) (9233833018228,9233833018236) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw64,pw85,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower (2-qHi) (2-qLo) (8192/301:ℚ) (39400844988224,39400844989615) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (301/8192:ℚ) (151/4096:ℚ) pw94.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((301/8192:ℚ):ℝ) ((151/4096:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(301/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower qLo qHi (1/32768:ℚ) (696916,696919) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (99/8192:ℚ) (199/16384:ℚ) pw84.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((99/8192:ℚ):ℝ) ((199/16384:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(99/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100010110110 : Fin 3 → ℚ := ![(31/128:ℚ), (99/512:ℚ), (-8041399/8388608:ℚ)]

private def mixed_11000000001001001100010110110 : ℚ := (-8:ℚ)

private def form_11000000001001001100010110110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100010110110 mixed_11000000001001001100010110110

private theorem check_11000000001001001100010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100010110110) (cross:=mixed_11000000001001001100010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100010110110) (ps:=profiles) box_11000000001001001100010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000000001001001100010110111 : RayRectangle := box_1100000000100100110001011011.half true true

private def box_110000000010010011000101101110 : RayRectangle := box_11000000001001001100010110111.half false false

private def pw96 := cornerPower qLo qHi (603/16384:ℚ) (53333626324,53333626329) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (16776157/16777216:ℚ) (9998999569236,9998999569239) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (204835/16777216:ℚ) (9278255255,9278255259) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (618531/16777216:ℚ) (53478675926,53478675931) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (15954909/16777216:ℚ) (9234370575708,9234370575716) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw96,pw85,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (33553441/33554432:ℚ) (9999531899609,9999531899612) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (410591/33554432:ℚ) (9311337591,9311337594) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1235935/33554432:ℚ) (53401476098,53401476103) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (31908897/33554432:ℚ) (9233948142621,9233948142629) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw96,pw27,![pw101,pw102,pw103,pw104]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (301/8192:ℚ) (603/16384:ℚ) pw94.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((301/8192:ℚ):ℝ) ((603/16384:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(301/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (16384/199:ℚ) (62378091124034,62378091126970) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (199/16384:ℚ) (25/2048:ℚ) pw105.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((199/16384:ℚ):ℝ) ((25/2048:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(199/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000101101110 : Fin 3 → ℚ := ![(547/1024:ℚ), (1103/1024:ℚ), (-8131597/8388608:ℚ)]

private def mixed_110000000010010011000101101110 : ℚ := (-32:ℚ)

private def form_110000000010010011000101101110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000101101110 mixed_110000000010010011000101101110

private theorem check_110000000010010011000101101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000101101110) (cross:=mixed_110000000010010011000101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000101101110) (ps:=profiles) box_110000000010010011000101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110000000010010011000101101111 : RayRectangle := box_11000000001001001100010110111.half false true

private theorem check_110000000010010011000101101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101101111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011000101101111) (main:=2) ![⟨(53403736022,53403736027),
    (1449117966364,1449117966418),
    (1450523253551,1450523253605)⟩,⟨(9239015255,9239015258),
    (757644051127,757644051165),
    (759868836481,759868836519)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9234402682749,9234402682757),
    (9709952718505,9709952718513),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010110111 :=
  adaptiveCornerCheck_split box_11000000001001001100010110111 false check_110000000010010011000101101110 check_110000000010010011000101101111

private theorem check_1100000000100100110001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011011 :=
  adaptiveCornerCheck_split box_1100000000100100110001011011 true check_11000000001001001100010110110 check_11000000001001001100010110111

private theorem check_110000000010010011000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101101 :=
  adaptiveCornerCheck_split box_110000000010010011000101101 false check_1100000000100100110001011010 check_1100000000100100110001011011

private theorem check_11000000001001001100010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010110 :=
  adaptiveCornerCheck_split box_11000000001001001100010110 true check_110000000010010011000101100 check_110000000010010011000101101

private def box_11000000001001001100010111 : RayRectangle := box_1100000000100100110001011.half false true

private def box_110000000010010011000101110 : RayRectangle := box_11000000001001001100010111.half true false

private def box_1100000000100100110001011100 : RayRectangle := box_110000000010010011000101110.half false false

private def pw106 := cornerPower qLo qHi (303/8192:ℚ) (53754794076,53754794080) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33551549/33554432:ℚ) (9998638232928,9998638232931) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (404291/33554432:ℚ) (9085911274,9085911277) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1243971/33554432:ℚ) (53952843295,53952843300) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (31909053/33554432:ℚ) (9234019694303,9234019694311) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw106,pw43,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (33553809/33554432:ℚ) (9999705724036,9999705724039) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (406127/33554432:ℚ) (9151396328,9151396331) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1241711/33554432:ℚ) (53797568622,53797568627) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (31907217/33554432:ℚ) (9233177599009,9233177599017) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw106,pw59,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower (2-qHi) (2-qLo) (4096/151:ℚ) (39346644016895,39346644018282) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (151/4096:ℚ) (303/8192:ℚ) pw115.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((151/4096:ℚ):ℝ) ((303/8192:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(151/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110001011100 : Fin 3 → ℚ := ![(299/1024:ℚ), (697/2048:ℚ), (-16113503/16777216:ℚ)]

private def mixed_1100000000100100110001011100 : ℚ := (-12:ℚ)

private def form_1100000000100100110001011100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110001011100 mixed_1100000000100100110001011100

private theorem check_1100000000100100110001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110001011100) (cross:=mixed_1100000000100100110001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110001011100) (ps:=profiles) box_1100000000100100110001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001011101 : RayRectangle := box_110000000010010011000101110.half false true

private theorem check_1100000000100100110001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110001011101) (main:=2) ![⟨(53895454875,53895454880),
    (1453330934254,1453330934308),
    (1456134771730,1456134771784)⟩,⟨(9056186580,9056186584),
    (750941692258,750941692296),
    (755414620860,755414620898)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9233463339496,9233463339504),
    (9709223564520,9709223564528),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101110 :=
  adaptiveCornerCheck_split box_110000000010010011000101110 false check_1100000000100100110001011100 check_1100000000100100110001011101

private def box_110000000010010011000101111 : RayRectangle := box_11000000001001001100010111.half true true

private theorem check_110000000010010011000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011000101111) (main:=2) ![⟨(53754794076,53754794080),
    (1450523253551,1450523253605),
    (1456134771730,1456134771784)⟩,⟨(9202341684,9202341687),
    (755414620860,755414620898),
    (759868836481,759868836519)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9232524031511,9232524031519),
    (9708494371681,9708494371689),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010111 :=
  adaptiveCornerCheck_split box_11000000001001001100010111 true check_110000000010010011000101110 check_110000000010010011000101111

private theorem check_1100000000100100110001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011 :=
  adaptiveCornerCheck_split box_1100000000100100110001011 false check_11000000001001001100010110 check_11000000001001001100010111

private theorem check_110000000010010011000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101 :=
  adaptiveCornerCheck_split box_110000000010010011000101 true check_1100000000100100110001010 check_1100000000100100110001011

private theorem check_11000000001001001100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010 :=
  adaptiveCornerCheck_split box_11000000001001001100010 false check_110000000010010011000100 check_110000000010010011000101

private def box_11000000001001001100011 : RayRectangle := box_1100000000100100110001.half true true

private def box_110000000010010011000110 : RayRectangle := box_11000000001001001100011.half false false

private def box_1100000000100100110001100 : RayRectangle := box_110000000010010011000110.half true false

private def box_11000000001001001100011000 : RayRectangle := box_1100000000100100110001100.half false false

private def pw116 := cornerPower qLo qHi (51/4096:ℚ) (9571491980,9571491983) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (33548237/33554432:ℚ) (9997073914864,9997073914867) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (423987/33554432:ℚ) (9797412362,9797412365) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1218611/33554432:ℚ) (52219966694,52219966699) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (31918029/33554432:ℚ) (9238137012628,9238137012636) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw11,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (149/4096:ℚ) (52355665684,52355665689) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (33547293/33554432:ℚ) (9996628062974,9996628062977) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (416739/33554432:ℚ) (9533284666,9533284669) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1227747/33554432:ℚ) (52841832751,52841832756) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (31917085/33554432:ℚ) (9237703965101,9237703965109) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw121,pw27,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (16775887/16777216:ℚ) (9998744507812,9998744507815) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (210225/16777216:ℚ) (9668186119,9668186122) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (611633/16777216:ℚ) (52536482108,52536482113) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (15956687/16777216:ℚ) (9236001665502,9236001665510) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw121,pw116,![pw126,pw127,pw128,pw129]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (149/4096:ℚ) pw42.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((149/4096:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (2048/25:ℚ) (62248455084616,62248455087543) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (25/2048:ℚ) (51/4096:ℚ) pw130.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((25/2048:ℚ):ℝ) ((51/4096:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(25/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100011000 : Fin 3 → ℚ := ![(35/128:ℚ), (627/2048:ℚ), (-16102603/16777216:ℚ)]

private def mixed_11000000001001001100011000 : ℚ := (-11:ℚ)

private def form_11000000001001001100011000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100011000 mixed_11000000001001001100011000

private theorem check_11000000001001001100011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100011000) (cross:=mixed_11000000001001001100011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100011000) (ps:=profiles) box_11000000001001001100011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11000000001001001100011001 : RayRectangle := box_1100000000100100110001100.half false true

private def box_110000000010010011000110010 : RayRectangle := box_11000000001001001100011001.half true false

private def pw131 := cornerPower qLo qHi (101/8192:ℚ) (9423189078,9423189082) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33549535/33554432:ℚ) (9997686973196,9997686973199) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (418593/33554432:ℚ) (9600593416,9600593419) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1225505/33554432:ℚ) (52688973576,52688973581) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (31915231/33554432:ℚ) (9236853488904,9236853488912) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw121,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (33553057/33554432:ℚ) (9999350518786,9999350518789) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (415071/33554432:ℚ) (9472878056,9472878059) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1230175/33554432:ℚ) (53007557635,53007557640) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (31910561/33554432:ℚ) (9234711371116,9234711371124) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw32,pw131,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (4096/149:ℚ) (39564988605574,39564988606975) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (149/4096:ℚ) (75/2048:ℚ) pw140.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((149/4096:ℚ):ℝ) ((75/2048:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(149/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (25/2048:ℚ) (101/8192:ℚ) pw130.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((25/2048:ℚ):ℝ) ((101/8192:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(25/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000110010 : Fin 3 → ℚ := ![(1079/4096:ℚ), (551/2048:ℚ), (-2012043/2097152:ℚ)]

private def mixed_110000000010010011000110010 : ℚ := (-10:ℚ)

private def form_110000000010010011000110010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000110010 mixed_110000000010010011000110010

private theorem check_110000000010010011000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000110010) (cross:=mixed_110000000010010011000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000110010) (ps:=profiles) box_110000000010010011000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt6 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_110000000010010011000110011 : RayRectangle := box_11000000001001001100011001.half true true

private def box_1100000000100100110001100110 : RayRectangle := box_110000000010010011000110011.half false false

private def pw141 := cornerPower qLo qHi (299/8192:ℚ) (52634401168,52634401172) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (33551297/33554432:ℚ) (9998519205552,9998519205555) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (416831/33554432:ℚ) (9536620568,9536620571) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1227839/33554432:ℚ) (52848108786,52848108790) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (31912897/33554432:ℚ) (9235782865787,9235782865795) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw141,pw131,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (33553539/33554432:ℚ) (9999578189701,9999578189704) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (418685/33554432:ℚ) (9603937990,9603937994) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1225597/33554432:ℚ) (52695242904,52695242909) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (31911043/33554432:ℚ) (9234932454873,9234932454881) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw141,pw116,![pw146,pw147,pw148,pw149]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (149/4096:ℚ) (299/8192:ℚ) pw140.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((149/4096:ℚ):ℝ) ((299/8192:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(149/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (8192/101:ℚ) (61991913968994,61991913971902) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (101/8192:ℚ) (51/4096:ℚ) pw150.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((101/8192:ℚ):ℝ) ((51/4096:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(101/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110001100110 : Fin 3 → ℚ := ![(589/2048:ℚ), (703/2048:ℚ), (-8055699/8388608:ℚ)]

private def mixed_1100000000100100110001100110 : ℚ := (-12:ℚ)

private def form_1100000000100100110001100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110001100110 mixed_1100000000100100110001100110

private theorem check_1100000000100100110001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110001100110) (cross:=mixed_1100000000100100110001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110001100110) (ps:=profiles) box_1100000000100100110001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001100111 : RayRectangle := box_110000000010010011000110011.half false true

private def box_11000000001001001100011001110 : RayRectangle := box_1100000000100100110001100111.half true false

private def pw151 := cornerPower qLo qHi (203/16384:ℚ) (9497233692,9497233695) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (16776209/16777216:ℚ) (9999048692452,9999048692455) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (208879/16777216:ℚ) (9570257434,9570257438) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (613359/16777216:ℚ) (52771655416,52771655421) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (15955985/16777216:ℚ) (9235357656717,9235357656725) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw141,pw151,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (33554179/33554432:ℚ) (9999880494287,9999880494290) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (415997/33554432:ℚ) (9506395642,9506395645) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1229053/33554432:ℚ) (52930950916,52930950921) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (31909635/33554432:ℚ) (9234286638924,9234286638932) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw32,pw151,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower (2-qHi) (2-qLo) (8192/299:ℚ) (39510015209852,39510015211250) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (299/8192:ℚ) (75/2048:ℚ) pw160.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((299/8192:ℚ):ℝ) ((75/2048:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(299/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (101/8192:ℚ) (203/16384:ℚ) pw150.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((101/8192:ℚ):ℝ) ((203/16384:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(101/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100011001110 : Fin 3 → ℚ := ![(245/1024:ℚ), (101/512:ℚ), (-16081797/16777216:ℚ)]

private def mixed_11000000001001001100011001110 : ℚ := (-8:ℚ)

private def form_11000000001001001100011001110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100011001110 mixed_11000000001001001100011001110

private theorem check_11000000001001001100011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100011001110) (cross:=mixed_11000000001001001100011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100011001110) (ps:=profiles) box_11000000001001001100011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt25 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_11000000001001001100011001111 : RayRectangle := box_1100000000100100110001100111.half true true

private theorem check_11000000001001001100011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011001111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100011001111) (main:=2) ![⟨(52773973651,52773973656),
    (1442076971159,1442076971213),
    (1444896290242,1444896290296)⟩,⟨(9534336154,9534336157),
    (766515649401,766515649440),
    (768722179496,768722179535)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9234872367600,9234872367608),
    (9709952718505,9709952718513),
    (9711046376646,9711046376655)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110001100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001100111 :=
  adaptiveCornerCheck_split box_1100000000100100110001100111 true check_11000000001001001100011001110 check_11000000001001001100011001111

private theorem check_110000000010010011000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110011 :=
  adaptiveCornerCheck_split box_110000000010010011000110011 false check_1100000000100100110001100110 check_1100000000100100110001100111

private theorem check_11000000001001001100011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011001 :=
  adaptiveCornerCheck_split box_11000000001001001100011001 true check_110000000010010011000110010 check_110000000010010011000110011

private theorem check_1100000000100100110001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001100 :=
  adaptiveCornerCheck_split box_1100000000100100110001100 false check_11000000001001001100011000 check_11000000001001001100011001

private def box_1100000000100100110001101 : RayRectangle := box_110000000010010011000110.half true true

private def box_11000000001001001100011010 : RayRectangle := box_1100000000100100110001101.half false false

private def box_110000000010010011000110100 : RayRectangle := box_11000000001001001100011010.half true false

private def pw161 := cornerPower qLo qHi (103/8192:ℚ) (9720647840,9720647844) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (33550469/33554432:ℚ) (9998128119286,9998128119289) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (425851/33554432:ℚ) (9865769124,9865769128) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1216379/33554432:ℚ) (52068452995,52068453000) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31916165/33554432:ℚ) (9237281934466,9237281934474) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw11,pw161,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (16777005/16777216:ℚ) (9999800666654,9999800666657) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (211155/16777216:ℚ) (9736063301,9736063304) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (610515/16777216:ℚ) (52384357817,52384357822) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (15955757/16777216:ℚ) (9235148495037,9235148495044) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw121,pw161,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (4096/51:ℚ) (61738942102367,61738942105257) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (51/4096:ℚ) (103/8192:ℚ) pw170.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((51/4096:ℚ):ℝ) ((103/8192:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(51/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000110100 : Fin 3 → ℚ := ![(967/4096:ℚ), (51/256:ℚ), (-16080265/16777216:ℚ)]

private def mixed_110000000010010011000110100 : ℚ := (-8:ℚ)

private def form_110000000010010011000110100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000110100 mixed_110000000010010011000110100

private theorem check_110000000010010011000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000110100) (cross:=mixed_110000000010010011000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000110100) (ps:=profiles) box_110000000010010011000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt30 pt23 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap15Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_110000000010010011000110101 : RayRectangle := box_11000000001001001100011010.half true true

private def box_1100000000100100110001101010 : RayRectangle := box_110000000010010011000110101.half false false

private def box_11000000001001001100011010100 : RayRectangle := box_1100000000100100110001101010.half true false

private def pw171 := cornerPower qLo qHi (207/16384:ℚ) (9795544551,9795544555) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1048487/1048576:ℚ) (9998654764549,9998654764552) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (13337/1048576:ℚ) (9900050010,9900050014) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (37977/1048576:ℚ) (51992824901,51992824906) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (997351/1048576:ℚ) (9236853947622,9236853947629) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw11,pw171,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (297/8192:ℚ) (52077476812,52077476817) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33552241/33554432:ℚ) (9998965088569,9998965088572) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (424079/33554432:ℚ) (9800782077,9800782080) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1218703/33554432:ℚ) (52226215369,52226215374) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31913841/33554432:ℚ) (9236215880075,9236215880083) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw176,pw161,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (33553357/33554432:ℚ) (9999492222450,9999492222453) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (425011/33554432:ℚ) (9834942863,9834942866) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1217587/33554432:ℚ) (52150434861,52150434866) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (31912909/33554432:ℚ) (9235788370159,9235788370167) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw176,pw171,![pw181,pw182,pw183,pw184]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (297/8192:ℚ) pw42.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((297/8192:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (8192/103:ℚ) (61489455557017,61489455559889) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (103/8192:ℚ) (207/16384:ℚ) pw185.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((103/8192:ℚ):ℝ) ((207/16384:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(103/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100011010100 : Fin 3 → ℚ := ![(241/1024:ℚ), (205/1024:ℚ), (-16080027/16777216:ℚ)]

private def mixed_11000000001001001100011010100 : ℚ := (-8:ℚ)

private def form_11000000001001001100011010100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100011010100 mixed_11000000001001001100011010100

private theorem check_11000000001001001100011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100011010100) (cross:=mixed_11000000001001001100011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100011010100) (ps:=profiles) box_11000000001001001100011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11000000001001001100011010101 : RayRectangle := box_1100000000100100110001101010.half true true

private def box_110000000010010011000110101010 : RayRectangle := box_11000000001001001100011010101.half false false

private def pw186 := cornerPower qLo qHi (593/16384:ℚ) (51938587593,51938587598) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33552471/33554432:ℚ) (9999073726433,9999073726436) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (425897/33554432:ℚ) (9867458257,9867458261) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1216425/33554432:ℚ) (52071573949,52071573954) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (31914071/33554432:ℚ) (9236321382573,9236321382581) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw186,pw171,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (33553585/33554432:ℚ) (9999599917730,9999599917733) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (426831/33554432:ℚ) (9901778075,9901778079) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1215311/33554432:ℚ) (51996011993,51996011998) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31913137/33554432:ℚ) (9235892953455,9235892953463) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw186,pw6,![pw191,pw192,pw193,pw194]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (593/16384:ℚ) pw42.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((593/16384:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw195 := cornerPower (2-qHi) (2-qLo) (16384/207:ℚ) (61365993811350,61365993814213) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (207/16384:ℚ) (13/1024:ℚ) pw195.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((207/16384:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw195 (B:=(207/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000110101010 : Fin 3 → ℚ := ![(137/1024:ℚ), (-45/512:ℚ), (-8009333/8388608:ℚ)]

private def mixed_110000000010010011000110101010 : ℚ := (0:ℚ)

private def form_110000000010010011000110101010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000110101010 mixed_110000000010010011000110101010

private theorem check_110000000010010011000110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000110101010) (cross:=mixed_110000000010010011000110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000110101010) (ps:=profiles) box_110000000010010011000110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt3 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_110000000010010011000110101011 : RayRectangle := box_11000000001001001100011010101.half false true

private theorem check_110000000010010011000110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110101011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011000110101011) (main:=2) ![⟨(52008015091,52008015096),
    (1435011499410,1435011499464),
    (1436426565840,1436426565894)⟩,⟨(9833072415,9833072419),
    (775314985286,775314985325),
    (777503760933,777503760972)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9710681833643,9710681833651),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011010101 :=
  adaptiveCornerCheck_split box_11000000001001001100011010101 false check_110000000010010011000110101010 check_110000000010010011000110101011

private theorem check_1100000000100100110001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101010 :=
  adaptiveCornerCheck_split box_1100000000100100110001101010 true check_11000000001001001100011010100 check_11000000001001001100011010101

private def box_1100000000100100110001101011 : RayRectangle := box_110000000010010011000110101.half false true

private theorem check_1100000000100100110001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110001101011) (main:=2) ![⟨(52216502874,52216502879),
    (1436426565840,1436426565894),
    (1439253735895,1439253735949)⟩,⟨(9795544551,9795544555),
    (773121816694,773121816733),
    (777503760933,777503760972)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9709952718505,9709952718513),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110101 :=
  adaptiveCornerCheck_split box_110000000010010011000110101 false check_1100000000100100110001101010 check_1100000000100100110001101011

private theorem check_11000000001001001100011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011010 :=
  adaptiveCornerCheck_split box_11000000001001001100011010 true check_110000000010010011000110100 check_110000000010010011000110101

private def box_11000000001001001100011011 : RayRectangle := box_1100000000100100110001101.half false true

private def box_110000000010010011000110110 : RayRectangle := box_11000000001001001100011011.half true false

private def box_1100000000100100110001101100 : RayRectangle := box_110000000010010011000110110.half false false

private def box_11000000001001001100011011000 : RayRectangle := box_1100000000100100110001101100.half true false

private def box_110000000010010011000110110000 : RayRectangle := box_11000000001001001100011011000.half false false

private def pw196 := cornerPower qLo qHi (205/16384:ℚ) (9645963507,9645963510) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (33552893/33554432:ℚ) (9999273054430,9999273054433) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (421379/33554432:ℚ) (9702066309,9702066312) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1222147/33554432:ℚ) (52460331577,52460331582) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (31912445/33554432:ℚ) (9235575535327,9235575535335) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw121,pw196,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (597/16384:ℚ) (52494965147,52494965152) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (33552657/33554432:ℚ) (9999161581720,9999161581723) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (419567/33554432:ℚ) (9636024091,9636024095) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1224431/33554432:ℚ) (52615806352,52615806357) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (31912209/33554432:ℚ) (9235467283823,9235467283831) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw201,pw116,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (2097111/2097152:ℚ) (9999690136474,9999690136477) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (26281/2097152:ℚ) (9669862687,9669862691) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (76457/2097152:ℚ) (52539613387,52539613392) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1994455/2097152:ℚ) (9235041162748,9235041162755) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw201,pw196,![pw206,pw207,pw208,pw209]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (149/4096:ℚ) (597/16384:ℚ) pw140.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((149/4096:ℚ):ℝ) ((597/16384:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(149/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (51/4096:ℚ) (205/16384:ℚ) pw170.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((51/4096:ℚ):ℝ) ((205/16384:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(51/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000110110000 : Fin 3 → ℚ := ![(141/1024:ℚ), (-95/1024:ℚ), (-8010007/8388608:ℚ)]

private def mixed_110000000010010011000110110000 : ℚ := (0:ℚ)

private def form_110000000010010011000110110000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000110110000 mixed_110000000010010011000110110000

private theorem check_110000000010010011000110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000110110000) (cross:=mixed_110000000010010011000110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000110110000) (ps:=profiles) box_110000000010010011000110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_110000000010010011000110110001 : RayRectangle := box_11000000001001001100011011000.half false true

private theorem check_110000000010010011000110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110110001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011000110110001) (main:=2) ![⟨(52564666094,52564666098),
    (1440665844209,1440665844263),
    (1442076971159,1442076971213)⟩,⟨(9608701115,9608701119),
    (768722179496,768722179535),
    (770924224952,770924224991)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9710317280929,9710317280938),
    (9711046376646,9711046376655)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011011000 :=
  adaptiveCornerCheck_split box_11000000001001001100011011000 false check_110000000010010011000110110000 check_110000000010010011000110110001

private def box_11000000001001001100011011001 : RayRectangle := box_1100000000100100110001101100.half true true

private theorem check_11000000001001001100011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011011001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100011011001) (main:=2) ![⟨(52494965147,52494965152),
    (1439253735895,1439253735949),
    (1442076971159,1442076971213)⟩,⟨(9683279099,9683279103),
    (770924224952,770924224991),
    (773121816694,773121816733)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9234872367600,9234872367608),
    (9709952718505,9709952718513),
    (9711046376646,9711046376655)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101100 :=
  adaptiveCornerCheck_split box_1100000000100100110001101100 true check_11000000001001001100011011000 check_11000000001001001100011011001

private def box_1100000000100100110001101101 : RayRectangle := box_110000000010010011000110110.half false true

private theorem check_1100000000100100110001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110001101101) (main:=2) ![⟨(52773973651,52773973656),
    (1442076971159,1442076971213),
    (1444896290242,1444896290296)⟩,⟨(9645963507,9645963510),
    (768722179496,768722179535),
    (773121816694,773121816733)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9233463339496,9233463339504),
    (9709223564520,9709223564528),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011000110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110110 :=
  adaptiveCornerCheck_split box_110000000010010011000110110 false check_1100000000100100110001101100 check_1100000000100100110001101101

private def box_110000000010010011000110111 : RayRectangle := box_11000000001001001100011011.half true true

private theorem check_110000000010010011000110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010011000110111) (main:=2) ![(5223/1048576:ℚ), (477/524288:ℚ), (1:ℚ)] ![(5579/1048576:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001100011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011011 :=
  adaptiveCornerCheck_split box_11000000001001001100011011 true check_110000000010010011000110110 check_110000000010010011000110111

private theorem check_1100000000100100110001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101 :=
  adaptiveCornerCheck_split box_1100000000100100110001101 false check_11000000001001001100011010 check_11000000001001001100011011

private theorem check_110000000010010011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110 :=
  adaptiveCornerCheck_split box_110000000010010011000110 true check_1100000000100100110001100 check_1100000000100100110001101

private def box_110000000010010011000111 : RayRectangle := box_11000000001001001100011.half false true

private def box_1100000000100100110001110 : RayRectangle := box_110000000010010011000111.half true false

private def box_11000000001001001100011100 : RayRectangle := box_1100000000100100110001110.half false false

private def box_110000000010010011000111000 : RayRectangle := box_11000000001001001100011100.half true false

private def box_1100000000100100110001110000 : RayRectangle := box_110000000010010011000111000.half false false

private def box_11000000001001001100011100000 : RayRectangle := box_1100000000100100110001110000.half true false

private def pw210 := cornerPower qLo qHi (201/16384:ℚ) (9349358578,9349358581) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16775967/16777216:ℚ) (9998820081317,9998820081320) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (207073/16777216:ℚ) (9439440307,9439440311) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (615649/16777216:ℚ) (53084273568,53084273573) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (15955743/16777216:ℚ) (9235135651832,9235135651840) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw32,pw210,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (33553689/33554432:ℚ) (9999649042035,9999649042038) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (412391/33554432:ℚ) (9376118988,9376118991) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1233639/33554432:ℚ) (53244326813,53244326817) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (31909145/33554432:ℚ) (9234061891545,9234061891553) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw75,pw210,![pw215,pw216,pw217,pw218]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (25/2048:ℚ) (201/16384:ℚ) pw130.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((25/2048:ℚ):ℝ) ((201/16384:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(25/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100011100000 : Fin 3 → ℚ := ![(247/1024:ℚ), (25/128:ℚ), (-8041297/8388608:ℚ)]

private def mixed_11000000001001001100011100000 : ℚ := (-8:ℚ)

private def form_11000000001001001100011100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100011100000 mixed_11000000001001001100011100000

private theorem check_11000000001001001100011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100011100000) (cross:=mixed_11000000001001001100011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100011100000) (ps:=profiles) box_11000000001001001100011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt40 pt14 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap8Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_11000000001001001100011100001 : RayRectangle := box_1100000000100100110001110000.half true true

private theorem check_11000000001001001100011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011100001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100011100001) (main:=2) ![⟨(53053527628,53053527633),
    (1444896290242,1444896290296),
    (1447711711602,1447711711656)⟩,⟨(9386247036,9386247040),
    (762089009752,762089009791),
    (764304603376,764304603415)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9234872367600,9234872367608),
    (9709952718505,9709952718513),
    (9711046376646,9711046376655)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001110000 :=
  adaptiveCornerCheck_split box_1100000000100100110001110000 true check_11000000001001001100011100000 check_11000000001001001100011100001

private def box_1100000000100100110001110001 : RayRectangle := box_110000000010010011000111000.half false true

private theorem check_1100000000100100110001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001110001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110001110001) (main:=2) ![⟨(53333626324,53333626329),
    (1447711711602,1447711711656),
    (1450523253551,1450523253605)⟩,⟨(9349358578,9349358581),
    (759868836481,759868836519),
    (764304603376,764304603415)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9233463339496,9233463339504),
    (9709223564520,9709223564528),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000111000 :=
  adaptiveCornerCheck_split box_110000000010010011000111000 false check_1100000000100100110001110000 check_1100000000100100110001110001

private def box_110000000010010011000111001 : RayRectangle := box_11000000001001001100011100.half true true

private theorem check_110000000010010011000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000111001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011000111001) (main:=2) ![⟨(53193508933,53193508938),
    (1444896290242,1444896290296),
    (1450523253551,1450523253605)⟩,⟨(9497233692,9497233695),
    (764304603376,764304603415),
    (768722179496,768722179535)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9232524031511,9232524031519),
    (9708494371681,9708494371689),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011100 :=
  adaptiveCornerCheck_split box_11000000001001001100011100 true check_110000000010010011000111000 check_110000000010010011000111001

private def box_11000000001001001100011101 : RayRectangle := box_1100000000100100110001110.half false true

private theorem check_11000000001001001100011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001100011101) (main:=2) ![(5335/1048576:ℚ), (455/524288:ℚ), (1:ℚ)] ![(5697/1048576:ℚ), (1011/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100110001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001110 :=
  adaptiveCornerCheck_split box_1100000000100100110001110 false check_11000000001001001100011100 check_11000000001001001100011101

private def box_1100000000100100110001111 : RayRectangle := box_110000000010010011000111.half true true

private theorem check_1100000000100100110001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100110001111) (main:=2) ![(5279/1048576:ℚ), (939/1048576:ℚ), (1:ℚ)] ![(5697/1048576:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000111 :=
  adaptiveCornerCheck_split box_110000000010010011000111 true check_1100000000100100110001110 check_1100000000100100110001111

private theorem check_11000000001001001100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011 :=
  adaptiveCornerCheck_split box_11000000001001001100011 false check_110000000010010011000110 check_110000000010010011000111

private theorem check_1100000000100100110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001 :=
  adaptiveCornerCheck_split box_1100000000100100110001 true check_11000000001001001100010 check_11000000001001001100011

private theorem check_110000000010010011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000 :=
  adaptiveCornerCheck_split box_110000000010010011000 false check_1100000000100100110000 check_1100000000100100110001

private def box_110000000010010011001 : RayRectangle := box_11000000001001001100.half true true

private def box_1100000000100100110010 : RayRectangle := box_110000000010010011001.half false false

private def box_11000000001001001100100 : RayRectangle := box_1100000000100100110010.half true false

private def box_110000000010010011001000 : RayRectangle := box_11000000001001001100100.half false false

private def box_1100000000100100110010000 : RayRectangle := box_110000000010010011001000.half true false

private def pw219 := cornerPower qLo qHi (53/4096:ℚ) (10173198944,10173198948) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (33542823/33554432:ℚ) (9994516978358,9994516978361) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (445785/33554432:ℚ) (10607685464,10607685468) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1191257/33554432:ℚ) (50374349291,50374349295) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (31928999/33554432:ℚ) (9243169904568,9243169904576) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw219,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (73/2048:ℚ) (50694758453,50694758458) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (33545575/33554432:ℚ) (9995816669149,9995816669152) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (434841/33554432:ℚ) (10197906332,10197906335) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1204889/33554432:ℚ) (51291058117,51291058122) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (31923559/33554432:ℚ) (9240673977556,9240673977564) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw224,pw6,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (33550005/33554432:ℚ) (9997908962300,9997908962304) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (438603/33554432:ℚ) (10338095530,10338095533) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1200459/33554432:ℚ) (50992485604,50992485609) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (31919797/33554432:ℚ) (9238948079424,9238948079432) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw224,pw219,![pw229,pw230,pw231,pw232]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (73/2048:ℚ) pw21.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((73/2048:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw233 := cornerPower (2-qHi) (2-qLo) (1024/13:ℚ) (61243373168978,61243373171832) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (53/4096:ℚ) pw233.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((53/4096:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010000 : Fin 3 → ℚ := ![(1035/4096:ℚ), (563/2048:ℚ), (-16091093/16777216:ℚ)]

private def mixed_1100000000100100110010000 : ℚ := (-10:ℚ)

private def form_1100000000100100110010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010000 mixed_1100000000100100110010000

private theorem check_1100000000100100110010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010000) (cross:=mixed_1100000000100100110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010000) (ps:=profiles) box_1100000000100100110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010001 : RayRectangle := box_110000000010010011001000.half true true

private def box_11000000001001001100100010 : RayRectangle := box_1100000000100100110010001.half false false

private def pw234 := cornerPower qLo qHi (27/2048:ℚ) (10479102518,10479102521) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (16773611/16777216:ℚ) (9996594529919,9996594529922) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (224789/16777216:ℚ) (10751094064,10751094068) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (593429/16777216:ℚ) (50079834316,50079834321) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (15962603/16777216:ℚ) (9241429611553,9241429611561) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw234,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (145/4096:ℚ) (50145524379,50145524384) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33546419/33554432:ℚ) (9996215278678,9996215278681) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (442189/33554432:ℚ) (10472382646,10472382649) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1195853/33554432:ℚ) (50682733780,50682733785) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (31924403/33554432:ℚ) (9241061196986,9241061196994) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw239,pw219,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (8387707/8388608:ℚ) (9998297683773,9998297683776) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (111493/8388608:ℚ) (10614739036,10614739039) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (297861/8388608:ℚ) (50386883141,50386883146) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (7980155/8388608:ℚ) (9239325638146,9239325638154) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw239,pw234,![pw244,pw245,pw246,pw247]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (145/4096:ℚ) pw21.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((145/4096:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw248 := cornerPower (2-qHi) (2-qLo) (4096/53:ℚ) (60761109334491,60761109337310) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (53/4096:ℚ) (27/2048:ℚ) pw248.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((53/4096:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw248 (B:=(53/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100010 : Fin 3 → ℚ := ![(515/2048:ℚ), (1137/4096:ℚ), (-4022739/4194304:ℚ)]

private def mixed_11000000001001001100100010 : ℚ := (-10:ℚ)

private def form_11000000001001001100100010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100010 mixed_11000000001001001100100010

private theorem check_11000000001001001100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100010) (cross:=mixed_11000000001001001100100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100010) (ps:=profiles) box_11000000001001001100100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100011 : RayRectangle := box_1100000000100100110010001.half false true

private def box_110000000010010011001000110 : RayRectangle := box_11000000001001001100100011.half true false

private def pw249 := cornerPower qLo qHi (107/8192:ℚ) (10325732639,10325732642) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (33548625/33554432:ℚ) (9997257169676,9997257169679) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (444079/33554432:ℚ) (10543415722,10543415726) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (1193647/33554432:ℚ) (50534627903,50534627908) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (31922513/33554432:ℚ) (9240194090695,9240194090703) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw239,pw249,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (4194027/4194304:ℚ) (9998953280132,9998953280135) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (55061/4194304:ℚ) (10408604526,10408604530) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (149781/4194304:ℚ) (50843709729,50843709734) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3989739/4194304:ℚ) (9238083340018,9238083340025) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw224,pw249,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (4096/145:ℚ) (40014377834165,40014377835593) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (145/4096:ℚ) (73/2048:ℚ) pw258.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((145/4096:ℚ):ℝ) ((73/2048:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(145/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (53/4096:ℚ) (107/8192:ℚ) pw248.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((53/4096:ℚ):ℝ) ((107/8192:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw248 (B:=(53/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001000110 : Fin 3 → ℚ := ![(65/256:ℚ), (567/2048:ℚ), (-16092247/16777216:ℚ)]

private def mixed_110000000010010011001000110 : ℚ := (-10:ℚ)

private def form_110000000010010011001000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001000110 mixed_110000000010010011001000110

private theorem check_110000000010010011001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001000110) (cross:=mixed_110000000010010011001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001000110) (ps:=profiles) box_110000000010010011001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt44 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_110000000010010011001000111 : RayRectangle := box_11000000001001001100100011.half true true

private def box_1100000000100100110010001110 : RayRectangle := box_110000000010010011001000111.half false false

private def pw259 := cornerPower qLo qHi (291/8192:ℚ) (50419865401,50419865406) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (33550421/33554432:ℚ) (9998105447791,9998105447794) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (442283/33554432:ℚ) (10475911319,10475911322) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1195947/33554432:ℚ) (50689048281,50689048286) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31920213/33554432:ℚ) (9239138922489,9239138922497) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw259,pw249,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (33552627/33554432:ℚ) (9999147411493,9999147411496) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (444173/33554432:ℚ) (10546953209,10546953212) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (1193741/33554432:ℚ) (50540935589,50540935593) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (31918323/33554432:ℚ) (9238271882774,9238271882782) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw259,pw234,![pw264,pw265,pw266,pw267]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (145/4096:ℚ) (291/8192:ℚ) pw258.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((145/4096:ℚ):ℝ) ((291/8192:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(145/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw268 := cornerPower (2-qHi) (2-qLo) (8192/107:ℚ) (60524778359538,60524778362340) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (107/8192:ℚ) (27/2048:ℚ) pw268.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((107/8192:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(107/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010001110 : Fin 3 → ℚ := ![(573/2048:ℚ), (715/2048:ℚ), (-8053969/8388608:ℚ)]

private def mixed_1100000000100100110010001110 : ℚ := (-12:ℚ)

private def form_1100000000100100110010001110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010001110 mixed_1100000000100100110010001110

private theorem check_1100000000100100110010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010001110) (cross:=mixed_1100000000100100110010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010001110) (ps:=profiles) box_1100000000100100110010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010001111 : RayRectangle := box_110000000010010011001000111.half false true

private def box_11000000001001001100100011110 : RayRectangle := box_1100000000100100110010001111.half true false

private def pw269 := cornerPower qLo qHi (215/16384:ℚ) (10402313257,10402313261) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (33551525/33554432:ℚ) (9998626896965,9998626896968) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (443227/33554432:ℚ) (10511372525,10511372528) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (1194843/33554432:ℚ) (50614904799,50614904804) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (31919269/33554432:ℚ) (9238705857629,9238705857637) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw259,pw269,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (4194165/4194304:ℚ) (9999474745625,9999474745628) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (55179/4194304:ℚ) (10443981564,10443981568) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (149643/4194304:ℚ) (50769482796,50769482801) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (3989621/4194304:ℚ) (9237650293419,9237650293427) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw224,pw269,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower (2-qHi) (2-qLo) (8192/291:ℚ) (39957250034554,39957250035979) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (291/8192:ℚ) (73/2048:ℚ) pw278.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((291/8192:ℚ):ℝ) ((73/2048:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(291/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (107/8192:ℚ) (215/16384:ℚ) pw268.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((107/8192:ℚ):ℝ) ((215/16384:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(107/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100011110 : Fin 3 → ℚ := ![(253/2048:ℚ), (-5/64:ℚ), (-4003651/4194304:ℚ)]

private def mixed_11000000001001001100100011110 : ℚ := (0:ℚ)

private def form_11000000001001001100100011110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100011110 mixed_11000000001001001100100011110

private theorem check_11000000001001001100100011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100011110) (cross:=mixed_11000000001001001100100011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100011110) (ps:=profiles) box_11000000001001001100100011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100011111 : RayRectangle := box_1100000000100100110010001111.half true true

private def box_110000000010010011001000111110 : RayRectangle := box_11000000001001001100100011111.half false false

private def pw279 := cornerPower qLo qHi (583/16384:ℚ) (50557242972,50557242977) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (33552423/33554432:ℚ) (9999051054147,9999051054150) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (442329/33554432:ℚ) (10477638276,10477638279) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1195993/33554432:ℚ) (50692138462,50692138467) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (31918119/33554432:ℚ) (9238178299330,9238178299338) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw279,pw269,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (16776763/16777216:ℚ) (9999572049174,9999572049177) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (221637/16777216:ℚ) (10513139228,10513139231) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (597445/16777216:ℚ) (50618060453,50618060458) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (15958587/16777216:ℚ) (9237744792355,9237744792363) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw279,pw234,![pw284,pw285,pw286,pw287]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (291/8192:ℚ) (583/16384:ℚ) pw278.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((291/8192:ℚ):ℝ) ((583/16384:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(291/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw288 := cornerPower (2-qHi) (2-qLo) (16384/215:ℚ) (60407781570488,60407781573282) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (215/16384:ℚ) (27/2048:ℚ) pw288.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((215/16384:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(215/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001000111110 : Fin 3 → ℚ := ![(341/1024:ℚ), (63/128:ℚ), (-16139873/16777216:ℚ)]

private def mixed_110000000010010011001000111110 : ℚ := (-16:ℚ)

private def form_110000000010010011001000111110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001000111110 mixed_110000000010010011001000111110

private theorem check_110000000010010011001000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001000111110) (cross:=mixed_110000000010010011001000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001000111110) (ps:=profiles) box_110000000010010011001000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt51 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_110000000010010011001000111111 : RayRectangle := box_11000000001001001100100011111.half false true

private def box_1100000000100100110010001111110 : RayRectangle := box_110000000010010011001000111111.half true false

private def pw289 := cornerPower qLo qHi (431/32768:ℚ) (10440681832,10440681836) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (33552975/33554432:ℚ) (9999311786580,9999311786583) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (442801/33554432:ℚ) (10495364428,10495364432) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1195441/33554432:ℚ) (50655060880,50655060885) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (31917647/33554432:ℚ) (9237961774273,9237961774281) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw279,pw289,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (2097117/2097152:ℚ) (9999735482135,9999735482138) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (27619/2097152:ℚ) (10461686691,10461686695) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (74787/2097152:ℚ) (50732384340,50732384344) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1994781/2097152:ℚ) (9237433772929,9237433772937) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw224,pw289,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower (2-qHi) (2-qLo) (16384/583:ℚ) (39928790198412,39928790199835) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (583/16384:ℚ) (73/2048:ℚ) pw298.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((583/16384:ℚ):ℝ) ((73/2048:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw298 (B:=(583/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw299 := cornerPower qLo qHi (1/65536:ℚ) (232304,232307) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (215/16384:ℚ) (431/32768:ℚ) pw288.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((215/16384:ℚ):ℝ) ((431/32768:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(215/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010001111110 : Fin 3 → ℚ := ![(127/1024:ℚ), (-5/64:ℚ), (-1000931/1048576:ℚ)]

private def mixed_1100000000100100110010001111110 : ℚ := (0:ℚ)

private def form_1100000000100100110010001111110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010001111110 mixed_1100000000100100110010001111110

private theorem check_1100000000100100110010001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010001111110) (cross:=mixed_1100000000100100110010001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010001111110) (ps:=profiles) box_1100000000100100110010001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt53 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010001111111 : RayRectangle := box_110000000010010011001000111111.half true true

private theorem check_1100000000100100110010001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001111111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010001111111) (main:=2) ![⟨(50625983480,50625983485),
    (1420805950052,1420805950105),
    (1422231031706,1422231031760)⟩,⟨(10459885664,10459885668),
    (793782511217,793782511257),
    (794859331818,794859331858)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237925534033,9237925534041),
    (9711410909941,9711410909949),
    (9711957691680,9711957691688)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000111111 :=
  adaptiveCornerCheck_split box_110000000010010011001000111111 true check_1100000000100100110010001111110 check_1100000000100100110010001111111

private theorem check_11000000001001001100100011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100011111 :=
  adaptiveCornerCheck_split box_11000000001001001100100011111 false check_110000000010010011001000111110 check_110000000010010011001000111111

private theorem check_1100000000100100110010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001111 :=
  adaptiveCornerCheck_split box_1100000000100100110010001111 true check_11000000001001001100100011110 check_11000000001001001100100011111

private theorem check_110000000010010011001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000111 :=
  adaptiveCornerCheck_split box_110000000010010011001000111 false check_1100000000100100110010001110 check_1100000000100100110010001111

private theorem check_11000000001001001100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100011 :=
  adaptiveCornerCheck_split box_11000000001001001100100011 true check_110000000010010011001000110 check_110000000010010011001000111

private theorem check_1100000000100100110010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001 :=
  adaptiveCornerCheck_split box_1100000000100100110010001 false check_11000000001001001100100010 check_11000000001001001100100011

private theorem check_110000000010010011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000 :=
  adaptiveCornerCheck_split box_110000000010010011001000 true check_1100000000100100110010000 check_1100000000100100110010001

private def box_110000000010010011001001 : RayRectangle := box_11000000001001001100100.half false true

private def box_1100000000100100110010010 : RayRectangle := box_110000000010010011001001.half true false

private def box_11000000001001001100100100 : RayRectangle := box_1100000000100100110010010.half false false

private def pw300 := cornerPower qLo qHi (147/4096:ℚ) (51246197511,51246197515) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33549141/33554432:ℚ) (9997500881604,9997500881607) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (431275/33554432:ℚ) (10065674277,10065674280) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (1209515/33554432:ℚ) (51603526725,51603526730) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (31918933/33554432:ℚ) (9238551717707,9238551717715) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw300,pw6,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (33553581/33554432:ℚ) (9999598028336,9999598028339) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (435027/33554432:ℚ) (10204820927,10204820931) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (1205075/33554432:ℚ) (51303608187,51303608192) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (31915181/33554432:ℚ) (9236830553053,9236830553061) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw300,pw219,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower (2-qHi) (2-qLo) (2048/73:ℚ) (39900399355298,39900399356719) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (73/2048:ℚ) (147/4096:ℚ) pw309.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((73/2048:ℚ):ℝ) ((147/4096:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw309 (B:=(73/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100100 : Fin 3 → ℚ := ![(525/2048:ℚ), (563/2048:ℚ), (-16093283/16777216:ℚ)]

private def mixed_11000000001001001100100100 : ℚ := (-10:ℚ)

private def form_11000000001001001100100100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100100 mixed_11000000001001001100100100

private theorem check_11000000001001001100100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100100) (cross:=mixed_11000000001001001100100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100100) (ps:=profiles) box_11000000001001001100100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap45Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100101 : RayRectangle := box_1100000000100100110010010.half false true

private def box_110000000010010011001001010 : RayRectangle := box_11000000001001001100100101.half true false

private def box_1100000000100100110010010100 : RayRectangle := box_110000000010010011001001010.half false false

private def pw310 := cornerPower qLo qHi (105/8192:ℚ) (10021504699,10021504703) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (16775681/16777216:ℚ) (9998549907008,9998549907011) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (216575/16777216:ℚ) (10135122384,10135122387) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (603647/16777216:ℚ) (51453419256,51453419261) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (15958529/16777216:ℚ) (9237691579318,9237691579326) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw300,pw310,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (295/8192:ℚ) (51522741956,51522741961) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (33550921/33554432:ℚ) (9998341610123,9998341610126) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (429495/33554432:ℚ) (9999908084,9999908087) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (1211831/33554432:ℚ) (51760226642,51760226647) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (31916617/33554432:ℚ) (9237489279063,9237489279070) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw315,pw6,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (4194143/4194304:ℚ) (9999391612772,9999391612775) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (53921/4194304:ℚ) (10069114748,10069114752) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (151201/4194304:ℚ) (51609815700,51609815705) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3989343/4194304:ℚ) (9236630094610,9236630094618) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw315,pw310,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower (2-qHi) (2-qLo) (4096/147:ℚ) (39787520238683,39787520240097) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (147/4096:ℚ) (295/8192:ℚ) pw324.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((147/4096:ℚ):ℝ) ((295/8192:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw324 (B:=(147/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (105/8192:ℚ) pw233.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((105/8192:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010010100 : Fin 3 → ℚ := ![(119/512:ℚ), (415/2048:ℚ), (-16078773/16777216:ℚ)]

private def mixed_1100000000100100110010010100 : ℚ := (-8:ℚ)

private def form_1100000000100100110010010100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010010100 mixed_1100000000100100110010010100

private theorem check_1100000000100100110010010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010010100) (cross:=mixed_1100000000100100110010010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010010100) (ps:=profiles) box_1100000000100100110010010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010010101 : RayRectangle := box_110000000010010011001001010.half false true

private def box_11000000001001001100100101010 : RayRectangle := box_1100000000100100110010010101.half true false

private def pw325 := cornerPower qLo qHi (209/16384:ℚ) (9945973403,9945973406) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (33552033/33554432:ℚ) (9998866842528,9998866842531) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (430431/33554432:ℚ) (10034470921,10034470924) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (1210719/33554432:ℚ) (51684967147,51684967152) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (31915681/33554432:ℚ) (9237059912510,9237059912518) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw315,pw325,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (33553811/33554432:ℚ) (9999706668737,9999706668740) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (428653/33554432:ℚ) (9968853921,9968853925) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (1213037/33554432:ℚ) (51841893677,51841893681) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (31913363/33554432:ℚ) (9235996619785,9235996619793) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw11,pw325,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower (2-qHi) (2-qLo) (8192/295:ℚ) (39731487307807,39731487309218) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (295/8192:ℚ) (37/1024:ℚ) pw334.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((295/8192:ℚ):ℝ) ((37/1024:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw334 (B:=(295/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (209/16384:ℚ) pw233.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((209/16384:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100101010 : Fin 3 → ℚ := ![(479/2048:ℚ), (207/1024:ℚ), (-8039777/8388608:ℚ)]

private def mixed_11000000001001001100100101010 : ℚ := (-8:ℚ)

private def form_11000000001001001100100101010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100101010 mixed_11000000001001001100100101010

private theorem check_11000000001001001100100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100101010) (cross:=mixed_11000000001001001100100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100101010) (ps:=profiles) box_11000000001001001100100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt3 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100101011 : RayRectangle := box_1100000000100100110010010101.half true true

private def box_110000000010010011001001010110 : RayRectangle := box_11000000001001001100100101011.half false false

private def pw335 := cornerPower qLo qHi (591/16384:ℚ) (51661220069,51661220074) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (16776461/16777216:ℚ) (9999286752379,9999286752382) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (214771/16777216:ℚ) (10001642561,10001642565) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (605939/16777216:ℚ) (51763408464,51763408469) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (15957261/16777216:ℚ) (9236528260500,9236528260508) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw335,pw325,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (16777017/16777216:ℚ) (9999812003108,9999812003111) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (215239/16777216:ℚ) (10036207608,10036207612) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (605383/16777216:ℚ) (51688147261,51688147265) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (15956793/16777216:ℚ) (9236098910434,9236098910442) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw335,pw310,![pw340,pw341,pw342,pw343]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (295/8192:ℚ) (591/16384:ℚ) pw334.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((295/8192:ℚ):ℝ) ((591/16384:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw334 (B:=(295/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw344 := cornerPower (2-qHi) (2-qLo) (16384/209:ℚ) (61121583897122,61121583899967) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (209/16384:ℚ) (105/8192:ℚ) pw344.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((209/16384:ℚ):ℝ) ((105/8192:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw344 (B:=(209/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001001010110 : Fin 3 → ℚ := ![(43/128:ℚ), (503/1024:ℚ), (-8070709/8388608:ℚ)]

private def mixed_110000000010010011001001010110 : ℚ := (-16:ℚ)

private def form_110000000010010011001001010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001001010110 mixed_110000000010010011001001010110

private theorem check_110000000010010011001001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001001010110) (cross:=mixed_110000000010010011001001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001001010110) (ps:=profiles) box_110000000010010011001001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt62 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_110000000010010011001001010111 : RayRectangle := box_11000000001001001100100101011.half false true

private theorem check_110000000010010011001001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001010111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001001010111) (main:=2) ![⟨(51730510556,51730510561),
    (1432178391947,1432178392000),
    (1433595442235,1433595442289)⟩,⟨(9983712689,9983712693),
    (779688173491,779688173530),
    (781868252471,781868252511)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9710681833643,9710681833651),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101011 :=
  adaptiveCornerCheck_split box_11000000001001001100100101011 false check_110000000010010011001001010110 check_110000000010010011001001010111

private theorem check_1100000000100100110010010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010101 :=
  adaptiveCornerCheck_split box_1100000000100100110010010101 true check_11000000001001001100100101010 check_11000000001001001100100101011

private theorem check_110000000010010011001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001010 :=
  adaptiveCornerCheck_split box_110000000010010011001001010 false check_1100000000100100110010010100 check_1100000000100100110010010101

private def box_110000000010010011001001011 : RayRectangle := box_11000000001001001100100101.half true true

private def box_1100000000100100110010010110 : RayRectangle := box_110000000010010011001001011.half false false

private def box_11000000001001001100100101100 : RayRectangle := box_1100000000100100110010010110.half true false

private def pw345 := cornerPower qLo qHi (211/16384:ℚ) (10097246685,10097246688) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (4194059/4194304:ℚ) (9999074198773,9999074198776) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (54261/4194304:ℚ) (10169931052,10169931056) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (150773/4194304:ℚ) (51378459813,51378459818) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (3989515/4194304:ℚ) (9237261291845,9237261291853) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw300,pw345,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower qLo qHi (33554255/33554432:ℚ) (9999916393180,9999916393183) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (432305/33554432:ℚ) (10103802623,10103802626) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1208497/33554432:ℚ) (51534704619,51534704624) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (31913807/33554432:ℚ) (9236200284091,9236200284099) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw315,pw345,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower (2-qHi) (2-qLo) (8192/105:ℚ) (61000616421502,61000616424338) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (105/8192:ℚ) (211/16384:ℚ) pw354.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((105/8192:ℚ):ℝ) ((211/16384:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw354 (B:=(105/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100101100 : Fin 3 → ℚ := ![(119/512:ℚ), (13/64:ℚ), (-8039439/8388608:ℚ)]

private def mixed_11000000001001001100100101100 : ℚ := (-8:ℚ)

private def form_11000000001001001100100101100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100101100 mixed_11000000001001001100100101100

private theorem check_11000000001001001100100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100101100) (cross:=mixed_11000000001001001100100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100101100) (ps:=profiles) box_11000000001001001100100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt67 pt62 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap46Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100101101 : RayRectangle := box_1100000000100100110010010110.half true true

private def box_110000000010010011001001011010 : RayRectangle := box_11000000001001001100100101101.half false false

private def box_1100000000100100110010010110100 : RayRectangle := box_110000000010010011001001011010.half true false

private def pw355 := cornerPower qLo qHi (423/32768:ℚ) (10135196556,10135196559) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (33553027/33554432:ℚ) (9999336348460,9999336348463) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (434557/33554432:ℚ) (10187351899,10187351903) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (1205629/33554432:ℚ) (51340995218,51340995223) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (31915651/33554432:ℚ) (9237046150883,9237046150891) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw300,pw355,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (589/16384:ℚ) (51384401071,51384401076) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (8388341/8388608:ℚ) (9999495528878,9999495528881) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (108299/8388608:ℚ) (10136828392,10136828395) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (301835/8388608:ℚ) (51456526554,51456526558) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (7978741/8388608:ℚ) (9236731011703,9236731011711) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw360,pw345,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (33553919/33554432:ℚ) (9999757682642,9999757682645) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (433665/33554432:ℚ) (10154228300,10154228304) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1206785/33554432:ℚ) (51419040955,51419040960) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (31914495/33554432:ℚ) (9236515875299,9236515875307) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw360,pw355,![pw365,pw366,pw367,pw368]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (147/4096:ℚ) (589/16384:ℚ) pw324.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((147/4096:ℚ):ℝ) ((589/16384:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw324 (B:=(147/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw369 := cornerPower (2-qHi) (2-qLo) (16384/211:ℚ) (60880461323013,60880461325841) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (211/16384:ℚ) (423/32768:ℚ) pw369.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((211/16384:ℚ):ℝ) ((423/32768:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw369 (B:=(211/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010010110100 : Fin 3 → ℚ := ![(33/256:ℚ), (-43/512:ℚ), (-8008275/8388608:ℚ)]

private def mixed_1100000000100100110010010110100 : ℚ := (0:ℚ)

private def form_1100000000100100110010010110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010010110100 mixed_1100000000100100110010010110100

private theorem check_1100000000100100110010010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010010110100) (cross:=mixed_1100000000100100110010010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010010110100) (ps:=profiles) box_1100000000100100110010010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010010110101 : RayRectangle := box_110000000010010011001001011010.half true true

private theorem check_1100000000100100110010010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010110101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010010110101) (main:=2) ![⟨(51315282119,51315282124),
    (1427921258565,1427921258618),
    (1429341302505,1429341302558)⟩,⟨(10154191189,10154191192),
    (785130309207,785130309247),
    (786215526055,786215526095)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236986058535,9236986058543),
    (9711046376646,9711046376655),
    (9711593172947,9711593172956)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001011010 :=
  adaptiveCornerCheck_split box_110000000010010011001001011010 true check_1100000000100100110010010110100 check_1100000000100100110010010110101

private def box_110000000010010011001001011011 : RayRectangle := box_11000000001001001100100101101.half false true

private theorem check_110000000010010011001001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001011011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001001011011) (main:=2) ![⟨(51453554354,51453554359),
    (1429341302505,1429341302558),
    (1430760346166,1430760346220)⟩,⟨(10135196556,10135196559),
    (784044027047,784044027086),
    (786215526055,786215526095)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9710681833643,9710681833651),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101101 :=
  adaptiveCornerCheck_split box_11000000001001001100100101101 false check_110000000010010011001001011010 check_110000000010010011001001011011

private theorem check_1100000000100100110010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010110 :=
  adaptiveCornerCheck_split box_1100000000100100110010010110 true check_11000000001001001100100101100 check_11000000001001001100100101101

private def box_1100000000100100110010010111 : RayRectangle := box_110000000010010011001001011.half false true

private theorem check_1100000000100100110010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010010111) (main:=2) ![⟨(51661220069,51661220074),
    (1430760346166,1430760346220),
    (1433595442235,1433595442289)⟩,⟨(10097246685,10097246688),
    (781868252471,781868252511),
    (786215526055,786215526095)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9709952718505,9709952718513),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001011 :=
  adaptiveCornerCheck_split box_110000000010010011001001011 false check_1100000000100100110010010110 check_1100000000100100110010010111

private theorem check_11000000001001001100100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101 :=
  adaptiveCornerCheck_split box_11000000001001001100100101 true check_110000000010010011001001010 check_110000000010010011001001011

private theorem check_1100000000100100110010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010 :=
  adaptiveCornerCheck_split box_1100000000100100110010010 false check_11000000001001001100100100 check_11000000001001001100100101

private def box_1100000000100100110010011 : RayRectangle := box_110000000010010011001001.half true true

private def box_11000000001001001100100110 : RayRectangle := box_1100000000100100110010011.half false false

private def box_110000000010010011001001100 : RayRectangle := box_11000000001001001100100110.half true false

private def box_1100000000100100110010011000 : RayRectangle := box_110000000010010011001001100.half false false

private def pw370 := cornerPower qLo qHi (293/8192:ℚ) (50970202750,50970202755) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (16775897/16777216:ℚ) (9998753954489,9998753954492) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (218407/16777216:ℚ) (10271341181,10271341184) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (601383/16777216:ℚ) (51147892187,51147892191) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (15958745/16777216:ℚ) (9237889752582,9237889752590) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw370,pw219,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (4194251/4194304:ℚ) (9999799721950,9999799721953) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (54837/4194304:ℚ) (10341570074,10341570077) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (150069/4194304:ℚ) (50998746992,50998746997) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (3989451/4194304:ℚ) (9237026425898,9237026425906) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw370,pw249,![pw375,pw376,pw377,pw378]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (73/2048:ℚ) (293/8192:ℚ) pw309.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((73/2048:ℚ):ℝ) ((293/8192:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw309 (B:=(73/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010011000 : Fin 3 → ℚ := ![(577/2048:ℚ), (713/2048:ℚ), (-16108891/16777216:ℚ)]

private def mixed_1100000000100100110010011000 : ℚ := (-12:ℚ)

private def form_1100000000100100110010011000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010011000 mixed_1100000000100100110010011000

private theorem check_1100000000100100110010011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010011000) (cross:=mixed_1100000000100100110010011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010011000) (ps:=profiles) box_1100000000100100110010011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt49 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap55Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010011001 : RayRectangle := box_110000000010010011001001100.half false true

private def box_11000000001001001100100110010 : RayRectangle := box_1100000000100100110010011001.half true false

private def box_110000000010010011001001100100 : RayRectangle := box_11000000001001001100100110010.half false false

private def pw379 := cornerPower qLo qHi (213/16384:ℚ) (10249361065,10249361069) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (33552901/33554432:ℚ) (9999276833174,9999276833177) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (437755/33554432:ℚ) (10306433550,10306433554) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (1201659/33554432:ℚ) (51073299496,51073299501) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (31916549/33554432:ℚ) (9237458085518,9237458085526) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw370,pw379,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (587/16384:ℚ) (51108131371,51108131376) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (2097043/2097152:ℚ) (9999176224296,9999176224299) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (27245/2097152:ℚ) (10238042503,10238042506) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (75245/2097152:ℚ) (51225694630,51225694635) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1994771/2097152:ℚ) (9237360376578,9237360376586) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw384,pw219,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (8388449/8388608:ℚ) (9999699583481,9999699583484) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (109215/8388608:ℚ) (10273055615,10273055618) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (300703/8388608:ℚ) (51150992662,51150992667) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (7978849/8388608:ℚ) (9236929177362,9236929177370) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw384,pw379,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower (2-qHi) (2-qLo) (8192/293:ℚ) (39843823509958,39843823511376) (by decide +kernel)

private def gap56Cap : ℚ := cornerBlendUpper qHi (293/8192:ℚ) (587/16384:ℚ) pw393.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((293/8192:ℚ):ℝ) ((587/16384:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw393 (B:=(293/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (53/4096:ℚ) (213/16384:ℚ) pw248.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((53/4096:ℚ):ℝ) ((213/16384:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw248 (B:=(53/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001001100100 : Fin 3 → ℚ := ![(171/512:ℚ), (503/1024:ℚ), (-8070121/8388608:ℚ)]

private def mixed_110000000010010011001001100100 : ℚ := (-16:ℚ)

private def form_110000000010010011001001100100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001001100100 mixed_110000000010010011001001100100

private theorem check_110000000010010011001001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001001100100) (cross:=mixed_110000000010010011001001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001001100100) (ps:=profiles) box_110000000010010011001001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_110000000010010011001001100101 : RayRectangle := box_11000000001001001100100110010.half false true

private theorem check_110000000010010011001001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001100101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001001100101) (main:=2) ![⟨(51177147257,51177147262),
    (1426500211938,1426500211991),
    (1427921258565,1427921258618)⟩,⟨(10211253798,10211253801),
    (786215526055,786215526095),
    (788382778007,788382778047)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9711046376646,9711046376655),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100110010 :=
  adaptiveCornerCheck_split box_11000000001001001100100110010 false check_110000000010010011001001100100 check_110000000010010011001001100101

private def box_11000000001001001100100110011 : RayRectangle := box_1100000000100100110010011001.half true true

private theorem check_11000000001001001100100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100110011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100100110011) (main:=2) ![⟨(51108131371,51108131376),
    (1425078160206,1425078160259),
    (1427921258565,1427921258618)⟩,⟨(10287520696,10287520699),
    (788382778007,788382778047),
    (790545811091,790545811131)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236751195171,9236751195179),
    (9710681833643,9710681833651),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011001 :=
  adaptiveCornerCheck_split box_1100000000100100110010011001 true check_11000000001001001100100110010 check_11000000001001001100100110011

private theorem check_110000000010010011001001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001100 :=
  adaptiveCornerCheck_split box_110000000010010011001001100 false check_1100000000100100110010011000 check_1100000000100100110010011001

private def box_110000000010010011001001101 : RayRectangle := box_11000000001001001100100110.half true true

private def box_1100000000100100110010011010 : RayRectangle := box_110000000010010011001001101.half false false

private def box_11000000001001001100100110100 : RayRectangle := box_1100000000100100110010011010.half true false

private def box_110000000010010011001001101000 : RayRectangle := box_11000000001001001100100110100.half false false

private def pw394 := cornerPower qLo qHi (585/16384:ℚ) (50832411745,50832411750) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (4194139/4194304:ℚ) (9999376497735,9999376497738) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (54949/4194304:ℚ) (10375067319,10375067322) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (149925/4194304:ℚ) (50921206584,50921206589) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (3989595/4194304:ℚ) (9237554877379,9237554877387) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw394,pw249,![pw395,pw396,pw397,pw398]⟩

private def pw399 := cornerPower qLo qHi (33554217/33554432:ℚ) (9999898443727,9999898443730) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (440535/33554432:ℚ) (10410364835,10410364838) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (1198295/33554432:ℚ) (50846870641,50846870646) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (31915817/33554432:ℚ) (9237122298646,9237122298653) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw394,pw269,![pw399,pw400,pw401,pw402]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (73/2048:ℚ) (585/16384:ℚ) pw309.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((73/2048:ℚ):ℝ) ((585/16384:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw309 (B:=(73/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001001101000 : Fin 3 → ℚ := ![(171/512:ℚ), (63/128:ℚ), (-2017557/2097152:ℚ)]

private def mixed_110000000010010011001001101000 : ℚ := (-16:ℚ)

private def form_110000000010010011001001101000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001001101000 mixed_110000000010010011001001101000

private theorem check_110000000010010011001001101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001001101000) (cross:=mixed_110000000010010011001001101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001001101000) (ps:=profiles) box_110000000010010011001001101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap58Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_110000000010010011001001101001 : RayRectangle := box_11000000001001001100100110100.half false true

private theorem check_110000000010010011001001101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001101001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001001101001) (main:=2) ![⟨(50901290039,50901290044),
    (1423655100941,1423655100995),
    (1425078160206,1425078160259)⟩,⟨(10363996843,10363996846),
    (790545811091,790545811131),
    (792704653176,792704653215)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9711046376646,9711046376655),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100110100 :=
  adaptiveCornerCheck_split box_11000000001001001100100110100 false check_110000000010010011001001101000 check_110000000010010011001001101001

private def box_11000000001001001100100110101 : RayRectangle := box_1100000000100100110010011010.half true true

private theorem check_11000000001001001100100110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100110101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100100110101) (main:=2) ![⟨(50832411745,50832411750),
    (1422231031706,1422231031760),
    (1425078160206,1425078160259)⟩,⟨(10440681832,10440681836),
    (792704653176,792704653215),
    (794859331818,794859331858)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236751195171,9236751195179),
    (9710681833643,9710681833651),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011010 :=
  adaptiveCornerCheck_split box_1100000000100100110010011010 true check_11000000001001001100100110100 check_11000000001001001100100110101

private def box_1100000000100100110010011011 : RayRectangle := box_110000000010010011001001101.half false true

private theorem check_1100000000100100110010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010011011) (main:=2) ![⟨(51108131371,51108131376),
    (1425078160206,1425078160259),
    (1427921258565,1427921258618)⟩,⟨(10402313257,10402313261),
    (790545811091,790545811131),
    (794859331818,794859331858)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9709952718505,9709952718513),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001101 :=
  adaptiveCornerCheck_split box_110000000010010011001001101 false check_1100000000100100110010011010 check_1100000000100100110010011011

private theorem check_11000000001001001100100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100110 :=
  adaptiveCornerCheck_split box_11000000001001001100100110 true check_110000000010010011001001100 check_110000000010010011001001101

private def box_11000000001001001100100111 : RayRectangle := box_1100000000100100110010011.half false true

private theorem check_11000000001001001100100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100100111) (main:=2) ![⟨(51522741956,51522741961),
    (1427921258565,1427921258618),
    (1433595442235,1433595442289)⟩,⟨(10325732639,10325732642),
    (786215526055,786215526095),
    (794859331818,794859331858)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9233463339496,9233463339504),
    (9708494371681,9708494371689),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011 :=
  adaptiveCornerCheck_split box_1100000000100100110010011 false check_11000000001001001100100110 check_11000000001001001100100111

private theorem check_110000000010010011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001 :=
  adaptiveCornerCheck_split box_110000000010010011001001 true check_1100000000100100110010010 check_1100000000100100110010011

private theorem check_11000000001001001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100 :=
  adaptiveCornerCheck_split box_11000000001001001100100 false check_110000000010010011001000 check_110000000010010011001001

private def box_11000000001001001100101 : RayRectangle := box_1100000000100100110010.half true true

private def box_110000000010010011001010 : RayRectangle := box_11000000001001001100101.half false false

private def box_1100000000100100110010100 : RayRectangle := box_110000000010010011001010.half true false

private def box_11000000001001001100101000 : RayRectangle := box_1100000000100100110010100.half false false

private def box_110000000010010011001010000 : RayRectangle := box_11000000001001001100101000.half true false

private def pw403 := cornerPower qLo qHi (109/8192:ℚ) (10633305359,10633305363) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (33549419/33554432:ℚ) (9997632184676,9997632184679) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (451477/33554432:ℚ) (10823159574,10823159577) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (1184661/33554432:ℚ) (49932982977,49932982981) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (31923307/33554432:ℚ) (9240558363437,9240558363445) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw403,![pw404,pw405,pw406,pw407]⟩

private def pw408 := cornerPower qLo qHi (33553029/33554432:ℚ) (9999337293148,9999337293151) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (447867/33554432:ℚ) (10686315299,10686315303) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (1189243/33554432:ℚ) (50239432008,50239432013) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (31918725/33554432:ℚ) (9238456298231,9238456298239) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw239,pw403,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower (2-qHi) (2-qLo) (2048/27:ℚ) (60291552280249,60291552283035) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (27/2048:ℚ) (109/8192:ℚ) pw412.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((27/2048:ℚ):ℝ) ((109/8192:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw412 (B:=(27/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001010000 : Fin 3 → ℚ := ![(461/2048:ℚ), (427/2048:ℚ), (-8037837/8388608:ℚ)]

private def mixed_110000000010010011001010000 : ℚ := (-8:ℚ)

private def form_110000000010010011001010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001010000 mixed_110000000010010011001010000

private theorem check_110000000010010011001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001010000) (cross:=mixed_110000000010010011001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001010000) (ps:=profiles) box_110000000010010011001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt79 pt47 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap33Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_110000000010010011001010001 : RayRectangle := box_11000000001001001100101000.half true true

private def box_1100000000100100110010100010 : RayRectangle := box_110000000010010011001010001.half false false

private def pw413 := cornerPower qLo qHi (55/4096:ℚ) (10788337983,10788337986) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (8387903/8388608:ℚ) (9998667989853,9998667989856) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (113345/8388608:ℚ) (10895554975,10895554979) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (295617/8388608:ℚ) (49786557792,49786557797) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (7980351/8388608:ℚ) (9239685310560,9239685310568) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw413,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (289/8192:ℚ) (49871736177,49871736181) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (33551225/33554432:ℚ) (9998485197826,9998485197829) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (449671/33554432:ℚ) (10754619200,10754619203) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1186951/33554432:ℚ) (50086054111,50086054115) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (31921017/33554432:ℚ) (9239507767537,9239507767545) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw418,pw403,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (33553421/33554432:ℚ) (9999522452661,9999522452664) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (451571/33554432:ℚ) (10826731412,10826731415) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (1184755/33554432:ℚ) (49939262842,49939262847) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (31919117/33554432:ℚ) (9238636127547,9238636127554) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw418,pw413,![pw423,pw424,pw425,pw426]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (289/8192:ℚ) pw21.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((289/8192:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw427 := cornerPower (2-qHi) (2-qLo) (8192/109:ℚ) (60061362117531,60061362120300) (by decide +kernel)

private def gap61Cap : ℚ := cornerBlendUpper qHi (109/8192:ℚ) (55/4096:ℚ) pw427.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((109/8192:ℚ):ℝ) ((55/4096:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw427 (B:=(109/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010100010 : Fin 3 → ℚ := ![(569/2048:ℚ), (719/2048:ℚ), (-8053607/8388608:ℚ)]

private def mixed_1100000000100100110010100010 : ℚ := (-12:ℚ)

private def form_1100000000100100110010100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010100010 mixed_1100000000100100110010100010

private theorem check_1100000000100100110010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010100010) (cross:=mixed_1100000000100100110010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010100010) (ps:=profiles) box_1100000000100100110010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010100011 : RayRectangle := box_110000000010010011001010001.half false true

private def box_11000000001001001100101000110 : RayRectangle := box_1100000000100100110010100011.half true false

private def pw428 := cornerPower qLo qHi (219/16384:ℚ) (10710718145,10710718149) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (33552323/33554432:ℚ) (9999003820280,9999003820283) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (450621/33554432:ℚ) (10790653073,10790653077) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (1185853/33554432:ℚ) (50012638600,50012638605) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (31920067/33554432:ℚ) (9239071943748,9239071943756) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw418,pw428,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (33554129/33554432:ℚ) (9999856876619,9999856876622) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (448815/33554432:ℚ) (10722188899,10722188902) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1188143/33554432:ℚ) (50165799724,50165799729) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (31917777/33554432:ℚ) (9238021410225,9238021410233) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw239,pw428,![pw433,pw434,pw435,pw436]⟩

private def pw437 := cornerPower (2-qHi) (2-qLo) (8192/289:ℚ) (40071785067557,40071785068989) (by decide +kernel)

private def gap62Cap : ℚ := cornerBlendUpper qHi (289/8192:ℚ) (145/4096:ℚ) pw437.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((289/8192:ℚ):ℝ) ((145/4096:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw437 (B:=(289/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (109/8192:ℚ) (219/16384:ℚ) pw427.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((109/8192:ℚ):ℝ) ((219/16384:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw427 (B:=(109/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100101000110 : Fin 3 → ℚ := ![(85/256:ℚ), (63/128:ℚ), (-16139293/16777216:ℚ)]

private def mixed_11000000001001001100101000110 : ℚ := (-16:ℚ)

private def form_11000000001001001100101000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100101000110 mixed_11000000001001001100101000110

private theorem check_11000000001001001100101000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100101000110) (cross:=mixed_11000000001001001100101000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100101000110) (ps:=profiles) box_11000000001001001100101000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt80 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_11000000001001001100101000111 : RayRectangle := box_1100000000100100110010100011.half true true

private def box_110000000010010011001010001110 : RayRectangle := box_11000000001001001100101000111.half false false

private def pw438 := cornerPower qLo qHi (579/16384:ℚ) (50008561126,50008561131) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (16776613/16777216:ℚ) (9999430345092,9999430345095) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (224859/16777216:ℚ) (10756400882,10756400886) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (593499/16777216:ℚ) (50089197556,50089197561) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (15959461/16777216:ℚ) (9238546671475,9238546671483) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw438,pw428,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower qLo qHi (33554325/33554432:ℚ) (9999949457993,9999949457996) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (450667/33554432:ℚ) (10792399000,10792399004) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (1185899/33554432:ℚ) (50015713498,50015713502) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (31917973/33554432:ℚ) (9238111323159,9238111323167) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw438,pw413,![pw443,pw444,pw445,pw446]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (289/8192:ℚ) (579/16384:ℚ) pw437.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((289/8192:ℚ):ℝ) ((579/16384:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw437 (B:=(289/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw447 := cornerPower (2-qHi) (2-qLo) (16384/219:ℚ) (59947384538429,59947384541190) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (219/16384:ℚ) (55/4096:ℚ) pw447.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((219/16384:ℚ):ℝ) ((55/4096:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw447 (B:=(219/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001010001110 : Fin 3 → ℚ := ![(85/256:ℚ), (63/128:ℚ), (-16139293/16777216:ℚ)]

private def mixed_110000000010010011001010001110 : ℚ := (-16:ℚ)

private def form_110000000010010011001010001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001010001110 mixed_110000000010010011001010001110

private theorem check_110000000010010011001010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001010001110) (cross:=mixed_110000000010010011001010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001010001110) (ps:=profiles) box_110000000010010011001010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt83 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_110000000010010011001010001111 : RayRectangle := box_11000000001001001100101000111.half false true

private theorem check_110000000010010011001010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010001111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010001111) (main:=2) ![⟨(50077025471,50077025475),
    (1415095449931,1415095449985),
    (1416524605944,1416524605998)⟩,⟨(10749502207,10749502211),
    (801298658074,801298658114),
    (803436952434,803436952474)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238160408418,9238160408426),
    (9711410909941,9711410909949),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101000111 :=
  adaptiveCornerCheck_split box_11000000001001001100101000111 false check_110000000010010011001010001110 check_110000000010010011001010001111

private theorem check_1100000000100100110010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100011 :=
  adaptiveCornerCheck_split box_1100000000100100110010100011 true check_11000000001001001100101000110 check_11000000001001001100101000111

private theorem check_110000000010010011001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010001 :=
  adaptiveCornerCheck_split box_110000000010010011001010001 false check_1100000000100100110010100010 check_1100000000100100110010100011

private theorem check_11000000001001001100101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101000 :=
  adaptiveCornerCheck_split box_11000000001001001100101000 true check_110000000010010011001010000 check_110000000010010011001010001

private def box_11000000001001001100101001 : RayRectangle := box_1100000000100100110010100.half false true

private def box_110000000010010011001010010 : RayRectangle := box_11000000001001001100101001.half true false

private def box_1100000000100100110010100100 : RayRectangle := box_110000000010010011001010010.half false false

private def box_11000000001001001100101001000 : RayRectangle := box_1100000000100100110010100100.half true false

private def pw448 := cornerPower qLo qHi (217/16384:ℚ) (10556100018,10556100021) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (33551929/33554432:ℚ) (9998817719642,9998817719645) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (446919/33554432:ℚ) (10650486090,10650486094) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (1190343/33554432:ℚ) (50313104142,50313104147) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (31919673/33554432:ℚ) (9238891193792,9238891193800) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw239,pw448,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (16776865/16777216:ℚ) (9999668408372,9999668408375) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (222559/16777216:ℚ) (10582540567,10582540570) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (596319/16777216:ℚ) (50466939243,50466939248) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (15958689/16777216:ℚ) (9237838374178,9237838374186) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw259,pw448,![pw453,pw454,pw455,pw456]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (27/2048:ℚ) (217/16384:ℚ) pw412.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((27/2048:ℚ):ℝ) ((217/16384:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw412 (B:=(27/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100101001000 : Fin 3 → ℚ := ![(681/2048:ℚ), (503/1024:ℚ), (-8069683/8388608:ℚ)]

private def mixed_11000000001001001100101001000 : ℚ := (-16:ℚ)

private def form_11000000001001001100101001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100101001000 mixed_11000000001001001100101001000

private theorem check_11000000001001001100101001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100101001000) (cross:=mixed_11000000001001001100101001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100101001000) (ps:=profiles) box_11000000001001001100101001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt88 pt51 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap37Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_11000000001001001100101001001 : RayRectangle := box_1100000000100100110010100100.half true true

private def box_110000000010010011001010010010 : RayRectangle := box_11000000001001001100101001001.half false false

private def pw457 := cornerPower qLo qHi (581/16384:ℚ) (50282625837,50282625842) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (16776415/16777216:ℚ) (9999243296839,9999243296842) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (223009/16777216:ℚ) (10616474404,10616474407) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (595745/16777216:ℚ) (50389966511,50389966516) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (15959263/16777216:ℚ) (9238365007822,9238365007830) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw457,pw448,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (16776965/16777216:ℚ) (9999762878508,9999762878511) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (223483/16777216:ℚ) (10652261386,10652261390) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (595195/16777216:ℚ) (50316252839,50316252844) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (15958789/16777216:ℚ) (9237930121403,9237930121411) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw457,pw403,![pw462,pw463,pw464,pw465]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (145/4096:ℚ) (581/16384:ℚ) pw258.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((145/4096:ℚ):ℝ) ((581/16384:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(145/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw466 := cornerPower (2-qHi) (2-qLo) (16384/217:ℚ) (60176081935611,60176081938388) (by decide +kernel)

private def gap68Cap : ℚ := cornerBlendUpper qHi (217/16384:ℚ) (109/8192:ℚ) pw466.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((217/16384:ℚ):ℝ) ((109/8192:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw466 (B:=(217/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001010010010 : Fin 3 → ℚ := ![(123/1024:ℚ), (-19/256:ℚ), (-16013433/16777216:ℚ)]

private def mixed_110000000010010011001010010010 : ℚ := (0:ℚ)

private def form_110000000010010011001010010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001010010010 mixed_110000000010010011001010010010

private theorem check_110000000010010011001010010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001010010010) (cross:=mixed_110000000010010011001010010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001010010010) (ps:=profiles) box_110000000010010011001010010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt80 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_110000000010010011001010010011 : RayRectangle := box_11000000001001001100101001001.half false true

private def box_1100000000100100110010100100110 : RayRectangle := box_110000000010010011001010010011.half true false

private def pw467 := cornerPower qLo qHi (435/32768:ℚ) (10594676733,10594676737) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (8388345/8388608:ℚ) (9999503086428,9999503086431) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (111623/8388608:ℚ) (10634362339,10634362343) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (297735/8388608:ℚ) (50353104697,50353104702) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (7979513/8388608:ℚ) (9238147563668,9238147563676) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw457,pw467,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (4194285/4194304:ℚ) (9999928202037,9999928202040) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (55699/4194304:ℚ) (10600407390,10600407394) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (149011/4194304:ℚ) (50430056652,50430056657) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (3989613/4194304:ℚ) (9237620934599,9237620934607) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw259,pw467,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower (2-qHi) (2-qLo) (16384/581:ℚ) (39985779150363,39985779151790) (by decide +kernel)

private def gap69Cap : ℚ := cornerBlendUpper qHi (581/16384:ℚ) (291/8192:ℚ) pw476.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((581/16384:ℚ):ℝ) ((291/8192:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw476 (B:=(581/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap70Cap : ℚ := cornerBlendUpper qHi (217/16384:ℚ) (435/32768:ℚ) pw466.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((217/16384:ℚ):ℝ) ((435/32768:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw466 (B:=(217/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010100100110 : Fin 3 → ℚ := ![(31/256:ℚ), (-19/256:ℚ), (-8007007/8388608:ℚ)]

private def mixed_1100000000100100110010100100110 : ℚ := (0:ℚ)

private def form_1100000000100100110010100100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010100100110 mixed_1100000000100100110010100100110

private theorem check_1100000000100100110010100100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010100100110) (cross:=mixed_1100000000100100110010100100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010100100110) (ps:=profiles) box_1100000000100100110010100100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt92 pt89 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010100100111 : RayRectangle := box_110000000010010011001010010011.half true true

private theorem check_1100000000100100110010100100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100100111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010100100111) (main:=2) ![⟨(50351228362,50351228366),
    (1417952739645,1417952739698),
    (1419379853521,1419379853574)⟩,⟨(10613984560,10613984564),
    (798083602853,798083602892),
    (799156307471,799156307510)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237925534033,9237925534041),
    (9711410909941,9711410909949),
    (9711957691680,9711957691688)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010010011 :=
  adaptiveCornerCheck_split box_110000000010010011001010010011 true check_1100000000100100110010100100110 check_1100000000100100110010100100111

private theorem check_11000000001001001100101001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001001 :=
  adaptiveCornerCheck_split box_11000000001001001100101001001 false check_110000000010010011001010010010 check_110000000010010011001010010011

private theorem check_1100000000100100110010100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100100 :=
  adaptiveCornerCheck_split box_1100000000100100110010100100 true check_11000000001001001100101001000 check_11000000001001001100101001001

private def box_1100000000100100110010100101 : RayRectangle := box_110000000010010011001010010.half false true

private def box_11000000001001001100101001010 : RayRectangle := box_1100000000100100110010100101.half true false

private def box_110000000010010011001010010100 : RayRectangle := box_11000000001001001100101001010.half false false

private def box_1100000000100100110010100101000 : RayRectangle := box_110000000010010011001010010100.half true false

private def pw477 := cornerPower qLo qHi (433/32768:ℚ) (10517575263,10517575266) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (33553179/33554432:ℚ) (9999408144853,9999408144856) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (444645/33554432:ℚ) (10564722528,10564722532) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (1193189/33554432:ℚ) (50503898871,50503898876) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (31917851/33554432:ℚ) (9238055356907,9238055356915) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw259,pw477,![pw478,pw479,pw480,pw481]⟩

private def pw482 := cornerPower qLo qHi (16777039/16777216:ℚ) (9999832786620,9999832786623) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (221873/16777216:ℚ) (10530887511,10530887515) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (597169/16777216:ℚ) (50581002882,50581002887) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (15958351/16777216:ℚ) (9237528271048,9237528271056) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw279,pw477,![pw482,pw483,pw484,pw485]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (27/2048:ℚ) (433/32768:ℚ) pw412.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((27/2048:ℚ):ℝ) ((433/32768:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw412 (B:=(27/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010100101000 : Fin 3 → ℚ := ![(125/1024:ℚ), (-5/64:ℚ), (-16013729/16777216:ℚ)]

private def mixed_1100000000100100110010100101000 : ℚ := (0:ℚ)

private def form_1100000000100100110010100101000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010100101000 mixed_1100000000100100110010100101000

private theorem check_1100000000100100110010100101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010100101000) (cross:=mixed_1100000000100100110010100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010100101000) (ps:=profiles) box_1100000000100100110010100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt94 pt55 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap41Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010100101001 : RayRectangle := box_110000000010010011001010010100.half true true

private theorem check_1100000000100100110010100101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100101001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010100101001) (main:=2) ![⟨(50488536942,50488536946),
    (1419379853521,1419379853574),
    (1420805950052,1420805950105)⟩,⟨(10536831142,10536831146),
    (795935118376,795935118416),
    (797009874268,797009874308)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237925534033,9237925534041),
    (9711410909941,9711410909949),
    (9711957691680,9711957691688)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001010010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010010100 :=
  adaptiveCornerCheck_split box_110000000010010011001010010100 true check_1100000000100100110010100101000 check_1100000000100100110010100101001

private def box_110000000010010011001010010101 : RayRectangle := box_11000000001001001100101001010.half false true

private theorem check_110000000010010011001010010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010010101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010010101) (main:=2) ![⟨(50625983480,50625983485),
    (1420805950052,1420805950105),
    (1422231031706,1422231031760)⟩,⟨(10517575263,10517575266),
    (794859331818,794859331858),
    (797009874268,797009874308)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9711046376646,9711046376655),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001010 :=
  adaptiveCornerCheck_split box_11000000001001001100101001010 false check_110000000010010011001010010100 check_110000000010010011001010010101

private def box_11000000001001001100101001011 : RayRectangle := box_1100000000100100110010100101.half true true

private theorem check_11000000001001001100101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100101001011) (main:=2) ![⟨(50557242972,50557242977),
    (1419379853521,1419379853574),
    (1422231031706,1422231031760)⟩,⟨(10594676733,10594676737),
    (797009874268,797009874308),
    (799156307471,799156307510)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236751195171,9236751195179),
    (9710681833643,9710681833651),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100101 :=
  adaptiveCornerCheck_split box_1100000000100100110010100101 true check_11000000001001001100101001010 check_11000000001001001100101001011

private theorem check_110000000010010011001010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010010 :=
  adaptiveCornerCheck_split box_110000000010010011001010010 false check_1100000000100100110010100100 check_1100000000100100110010100101

private def box_110000000010010011001010011 : RayRectangle := box_11000000001001001100101001.half true true

private theorem check_110000000010010011001010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010011) (main:=2) ![⟨(50419865401,50419865406),
    (1416524605944,1416524605998),
    (1422231031706,1422231031760)⟩,⟨(10710718145,10710718149),
    (799156307471,799156307510),
    (803436952434,803436952474)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9709952718505,9709952718513),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001 :=
  adaptiveCornerCheck_split box_11000000001001001100101001 true check_110000000010010011001010010 check_110000000010010011001010011

private theorem check_1100000000100100110010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100 :=
  adaptiveCornerCheck_split box_1100000000100100110010100 false check_11000000001001001100101000 check_11000000001001001100101001

private def box_1100000000100100110010101 : RayRectangle := box_110000000010010011001010.half true true

private def box_11000000001001001100101010 : RayRectangle := box_1100000000100100110010101.half false false

private def box_110000000010010011001010100 : RayRectangle := box_11000000001001001100101010.half true false

private def box_1100000000100100110010101000 : RayRectangle := box_110000000010010011001010100.half false false

private def box_11000000001001001100101010000 : RayRectangle := box_1100000000100100110010101000.half true false

private def box_110000000010010011001010100000 : RayRectangle := box_11000000001001001100101010000.half false false

private def pw486 := cornerPower qLo qHi (221/16384:ℚ) (10866164480,10866164484) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (8388177/8388608:ℚ) (9999185671123,9999185671126) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (113583/8388608:ℚ) (10931838502,10931838506) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (295343/8388608:ℚ) (49713438078,49713438083) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (7980113/8388608:ℚ) (9239248566159,9239248566166) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw486,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (577/16384:ℚ) (49735049631,49735049635) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (33552517/33554432:ℚ) (9999095454058,9999095454061) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (452475/33554432:ℚ) (10861104051,10861104055) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (1183611/33554432:ℚ) (49862855357,49862855362) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (31920261/33554432:ℚ) (9239160942937,9239160942945) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw491,pw413,![pw492,pw493,pw494,pw495]⟩

private def pw496 := cornerPower qLo qHi (33553613/33554432:ℚ) (9999613143496,9999613143499) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (453427/33554432:ℚ) (10897345239,10897345242) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (1182515/33554432:ℚ) (49789694287,49789694292) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (31919309/33554432:ℚ) (9238724207683,9238724207691) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw491,pw486,![pw496,pw497,pw498,pw499]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (577/16384:ℚ) pw21.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((577/16384:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw500 := cornerPower (2-qHi) (2-qLo) (4096/55:ℚ) (59834141039545,59834141042298) (by decide +kernel)

private def gap73Cap : ℚ := cornerBlendUpper qHi (55/4096:ℚ) (221/16384:ℚ) pw500.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((55/4096:ℚ):ℝ) ((221/16384:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw500 (B:=(55/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001010100000 : Fin 3 → ℚ := ![(119/1024:ℚ), (-9/128:ℚ), (-4002999/4194304:ℚ)]

private def mixed_110000000010010011001010100000 : ℚ := (0:ℚ)

private def form_110000000010010011001010100000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001010100000 mixed_110000000010010011001010100000

private theorem check_110000000010010011001010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001010100000) (cross:=mixed_110000000010010011001010100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001010100000) (ps:=profiles) box_110000000010010011001010100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_110000000010010011001010100001 : RayRectangle := box_11000000001001001100101010000.half false true

private def box_1100000000100100110010101000010 : RayRectangle := box_110000000010010011001010100001.half true false

private def pw501 := cornerPower qLo qHi (441/32768:ℚ) (10827225423,10827225427) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (33553065/33554432:ℚ) (9999354297541,9999354297544) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (452951/33554432:ℚ) (10879219075,10879219079) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (1183063/33554432:ℚ) (49826269866,49826269871) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (31919785/33554432:ℚ) (9238942574357,9238942574365) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw491,pw501,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (16776985/16777216:ℚ) (9999781772574,9999781772577) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (226023/16777216:ℚ) (10844787243,10844787247) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (592103/16777216:ℚ) (49902589875,49902589880) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (15959321/16777216:ℚ) (9238418222291,9238418222299) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw418,pw501,![pw506,pw507,pw508,pw509]⟩

private def pw510 := cornerPower (2-qHi) (2-qLo) (16384/577:ℚ) (40100594202350,40100594203783) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (577/16384:ℚ) (289/8192:ℚ) pw510.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((577/16384:ℚ):ℝ) ((289/8192:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw510 (B:=(577/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (55/4096:ℚ) (441/32768:ℚ) pw500.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((55/4096:ℚ):ℝ) ((441/32768:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw500 (B:=(55/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010101000010 : Fin 3 → ℚ := ![(35/64:ℚ), (541/512:ℚ), (-16266453/16777216:ℚ)]

private def mixed_1100000000100100110010101000010 : ℚ := (-32:ℚ)

private def form_1100000000100100110010101000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010101000010 mixed_1100000000100100110010101000010

private theorem check_1100000000100100110010101000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010101000010) (cross:=mixed_1100000000100100110010101000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010101000010) (ps:=profiles) box_1100000000100100110010101000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt83 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010101000011 : RayRectangle := box_110000000010010011001010100001.half true true

private theorem check_1100000000100100110010101000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010101000011) (main:=2) ![⟨(49803375597,49803375602),
    (1412234060958,1412234061011),
    (1413665269105,1413665269159)⟩,⟨(10846688503,10846688506),
    (804504586678,804504586718),
    (805571216614,805571216654)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238865044795,9238865044803),
    (9711775433527,9711775433535),
    (9712322200705,9712322200714)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100001 :=
  adaptiveCornerCheck_split box_110000000010010011001010100001 true check_1100000000100100110010101000010 check_1100000000100100110010101000011

private theorem check_11000000001001001100101010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101010000 :=
  adaptiveCornerCheck_split box_11000000001001001100101010000 false check_110000000010010011001010100000 check_110000000010010011001010100001

private def box_11000000001001001100101010001 : RayRectangle := box_1100000000100100110010101000.half true true

private def box_110000000010010011001010100010 : RayRectangle := box_11000000001001001100101010001.half false false

private def box_1100000000100100110010101000100 : RayRectangle := box_110000000010010011001010100010.half true false

private def pw511 := cornerPower qLo qHi (443/32768:ℚ) (10905155105,10905155109) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (4194157/4194304:ℚ) (9999444515467,9999444515470) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (56851/4194304:ℚ) (10949996956,10949996960) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (147603/4194304:ℚ) (49676893097,49676893102) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (3989997/4194304:ℚ) (9239030196815,9239030196823) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw511,![pw512,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (33554161/33554432:ℚ) (9999871991924,9999871991927) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (453903/33554432:ℚ) (10915482537,10915482540) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (1181967/33554432:ℚ) (49753128622,49753128627) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (31918833/33554432:ℚ) (9238505842913,9238505842921) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw491,pw511,![pw516,pw517,pw518,pw519]⟩

private def pw520 := cornerPower (2-qHi) (2-qLo) (16384/221:ℚ) (59721623588360,59721623591104) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (221/16384:ℚ) (443/32768:ℚ) pw520.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((221/16384:ℚ):ℝ) ((443/32768:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw520 (B:=(221/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010101000100 : Fin 3 → ℚ := ![(119/1024:ℚ), (-9/128:ℚ), (-4002999/4194304:ℚ)]

private def mixed_1100000000100100110010101000100 : ℚ := (0:ℚ)

private def form_1100000000100100110010101000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010101000100 mixed_1100000000100100110010101000100

private theorem check_1100000000100100110010101000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010101000100) (cross:=mixed_1100000000100100110010101000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010101000100) (ps:=profiles) box_1100000000100100110010101000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt101 pt98 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap72Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010101000101 : RayRectangle := box_110000000010010011001010100010.half true true

private theorem check_1100000000100100110010101000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101000101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010101000101) (main:=2) ![⟨(49666758290,49666758295),
    (1410801822968,1410801823021),
    (1412234060958,1412234061011)⟩,⟨(10924669740,10924669744),
    (806636845454,806636845494),
    (807701476396,807701476436)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238865044795,9238865044803),
    (9711775433527,9711775433535),
    (9712322200705,9712322200714)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100010 :=
  adaptiveCornerCheck_split box_110000000010010011001010100010 true check_1100000000100100110010101000100 check_1100000000100100110010101000101

private def box_110000000010010011001010100011 : RayRectangle := box_11000000001001001100101010001.half false true

private theorem check_110000000010010011001010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010100011) (main:=2) ![⟨(49803375597,49803375602),
    (1412234060958,1412234061011),
    (1413665269105,1413665269159)⟩,⟨(10905155105,10905155109),
    (805571216614,805571216654),
    (807701476396,807701476436)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238160408418,9238160408426),
    (9711410909941,9711410909949),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101010001 :=
  adaptiveCornerCheck_split box_11000000001001001100101010001 false check_110000000010010011001010100010 check_110000000010010011001010100011

private theorem check_1100000000100100110010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101000 :=
  adaptiveCornerCheck_split box_1100000000100100110010101000 true check_11000000001001001100101010000 check_11000000001001001100101010001

private def box_1100000000100100110010101001 : RayRectangle := box_110000000010010011001010100.half false true

private theorem check_1100000000100100110010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010101001) (main:=2) ![⟨(50008561126,50008561131),
    (1413665269105,1413665269159),
    (1416524605944,1416524605998)⟩,⟨(10866164480,10866164484),
    (803436952434,803436952474),
    (807701476396,807701476436)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9710681833643,9710681833651),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100 :=
  adaptiveCornerCheck_split box_110000000010010011001010100 false check_1100000000100100110010101000 check_1100000000100100110010101001

private def box_110000000010010011001010101 : RayRectangle := box_11000000001001001100101010.half true true

private theorem check_110000000010010011001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010101) (main:=2) ![⟨(49871736177,49871736181),
    (1410801822968,1410801823021),
    (1416524605944,1416524605998)⟩,⟨(11022435904,11022435907),
    (807701476396,807701476436),
    (811950084490,811950084530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9709952718505,9709952718513),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101010 :=
  adaptiveCornerCheck_split box_11000000001001001100101010 true check_110000000010010011001010100 check_110000000010010011001010101

private def box_11000000001001001100101011 : RayRectangle := box_1100000000100100110010101.half false true

private theorem check_11000000001001001100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001100101011) (main:=2) ![(625/131072:ℚ), (265/262144:ℚ), (1:ℚ)] ![(5345/1048576:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100110010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101 :=
  adaptiveCornerCheck_split box_1100000000100100110010101 false check_11000000001001001100101010 check_11000000001001001100101011

private theorem check_110000000010010011001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010 :=
  adaptiveCornerCheck_split box_110000000010010011001010 true check_1100000000100100110010100 check_1100000000100100110010101

private def box_110000000010010011001011 : RayRectangle := box_11000000001001001100101.half false true

private theorem check_110000000010010011001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001011) (main:=2) ![⟨(51246197511,51246197515),
    (1422231031706,1422231031760),
    (1433595442235,1433595442289)⟩,⟨(10788337983,10788337986),
    (794859331818,794859331858),
    (811950084490,811950084530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9229706319171,9229706319179),
    (9705577211643,9705577211652),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101 :=
  adaptiveCornerCheck_split box_11000000001001001100101 false check_110000000010010011001010 check_110000000010010011001011

private theorem check_1100000000100100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010 :=
  adaptiveCornerCheck_split box_1100000000100100110010 true check_11000000001001001100100 check_11000000001001001100101

private def box_1100000000100100110011 : RayRectangle := box_110000000010010011001.half false true

private theorem check_1100000000100100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110011) (main:=2) ![⟨(52913682503,52913682507),
    (1433595442235,1433595442289),
    (1456134771730,1456134771784)⟩,⟨(10479102518,10479102521),
    (777503760933,777503760972),
    (811950084490,811950084530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9222193971610,9222193971618),
    (9699741024425,9699741024433),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001 :=
  adaptiveCornerCheck_split box_110000000010010011001 false check_1100000000100100110010 check_1100000000100100110011

private theorem check_11000000001001001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100 :=
  adaptiveCornerCheck_split box_11000000001001001100 true check_110000000010010011000 check_110000000010010011001

private def box_11000000001001001101 : RayRectangle := box_1100000000100100110.half false true

private def box_110000000010010011010 : RayRectangle := box_11000000001001001101.half true false

private def box_1100000000100100110100 : RayRectangle := box_110000000010010011010.half false false

private def box_11000000001001001101000 : RayRectangle := box_1100000000100100110100.half true false

private def box_110000000010010011010000 : RayRectangle := box_11000000001001001101000.half false false

private def box_1100000000100100110100000 : RayRectangle := box_110000000010010011010000.half true false

private def box_11000000001001001101000000 : RayRectangle := box_1100000000100100110100000.half false false

private def box_110000000010010011010000000 : RayRectangle := box_11000000001001001101000000.half true false

private def box_1100000000100100110100000000 : RayRectangle := box_110000000010010011010000000.half false false

private def pw521 := cornerPower qLo qHi (97/8192:ℚ) (8838577715,8838577718) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (16775513/16777216:ℚ) (9998391204474,9998391204477) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (200359/16777216:ℚ) (8958970541,8958970544) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (624295/16777216:ℚ) (54270707912,54270707917) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (15954265/16777216:ℚ) (9233779813508,9233779813516) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw48,pw521,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (305/8192:ℚ) (54318250618,54318250623) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (33550493/33554432:ℚ) (9998139455040,9998139455043) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (397155/33554432:ℚ) (8833042695,8833042699) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (1253219/33554432:ℚ) (54589951536,54589951541) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (31907997/33554432:ℚ) (9233535348449,9233535348457) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw526,pw1,![pw527,pw528,pw529,pw530]⟩

private def pw531 := cornerPower qLo qHi (33552763/33554432:ℚ) (9999211649914,9999211649917) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (398981/33554432:ℚ) (8897497205,8897497209) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (1250949/33554432:ℚ) (54433312362,54433312366) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (31906171/33554432:ℚ) (9232697855867,9232697855875) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw526,pw521,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower (2-qHi) (2-qLo) (512/19:ℚ) (39239000164545,39239000165926) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (305/8192:ℚ) pw535.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((305/8192:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw535 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap78Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (97/8192:ℚ) pw22.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((97/8192:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110100000000 : Fin 3 → ℚ := ![(301/1024:ℚ), (693/2048:ℚ), (-16114327/16777216:ℚ)]

private def mixed_1100000000100100110100000000 : ℚ := (-12:ℚ)

private def form_1100000000100100110100000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110100000000 mixed_1100000000100100110100000000

private theorem check_1100000000100100110100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110100000000) (cross:=mixed_1100000000100100110100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110100000000) (ps:=profiles) box_1100000000100100110100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_1100000000100100110100000001 : RayRectangle := box_110000000010010011010000000.half false true

private def box_11000000001001001101000000010 : RayRectangle := box_1100000000100100110100000001.half true false

private def pw536 := cornerPower qLo qHi (193/16384:ℚ) (8766476277,8766476280) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (8387907/8388608:ℚ) (9998675547173,9998675547176) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (99517/8388608:ℚ) (8865248331,8865248335) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (313021/8388608:ℚ) (54511611184,54511611189) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (7976771/8388608:ℚ) (9233116598653,9233116598661) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw526,pw536,![pw537,pw538,pw539,pw540]⟩

private def pw541 := cornerPower qLo qHi (153/4096:ℚ) (54600791312,54600791317) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33552225/33554432:ℚ) (9998957531169,9998957531172) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (395423/33554432:ℚ) (8772066189,8772066192) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (1255583/33554432:ℚ) (54753253604,54753253609) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (31905633/33554432:ℚ) (9232451108197,9232451108205) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw541,pw1,![pw542,pw543,pw544,pw545]⟩

private def pw546 := cornerPower qLo qHi (33553361/33554432:ℚ) (9999494111837,9999494111840) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (396335/33554432:ℚ) (8804154479,8804154483) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (1254447/33554432:ℚ) (54674757722,54674757727) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (31904721/33554432:ℚ) (9232032835179,9232032835187) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw541,pw536,![pw546,pw547,pw548,pw549]⟩

private def pw550 := cornerPower (2-qHi) (2-qLo) (8192/305:ℚ) (39185553276602,39185553277980) (by decide +kernel)

private def gap79Cap : ℚ := cornerBlendUpper qHi (305/8192:ℚ) (153/4096:ℚ) pw550.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((305/8192:ℚ):ℝ) ((153/4096:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw550 (B:=(305/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap80Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (193/16384:ℚ) pw22.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((193/16384:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001101000000010 : Fin 3 → ℚ := ![(127/512:ℚ), (97/512:ℚ), (-16085657/16777216:ℚ)]

private def mixed_11000000001001001101000000010 : ℚ := (-8:ℚ)

private def form_11000000001001001101000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001101000000010 mixed_11000000001001001101000000010

private theorem check_11000000001001001101000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001101000000010) (cross:=mixed_11000000001001001101000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001101000000010) (ps:=profiles) box_11000000001001001101000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_11000000001001001101000000011 : RayRectangle := box_1100000000100100110100000001.half true true

private theorem check_11000000001001001101000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001101000000011) (main:=2) ![⟨(54459453340,54459453345),
    (1458934783856,1458934783911),
    (1461730988369,1461730988424)⟩,⟨(8802499750,8802499753),
    (744196618339,744196618377),
    (746449779893,746449779931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9232993681095,9232993681103),
    (9709223564520,9709223564528),
    (9710317280929,9710317280938)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100000001 :=
  adaptiveCornerCheck_split box_1100000000100100110100000001 true check_11000000001001001101000000010 check_11000000001001001101000000011

private theorem check_110000000010010011010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010000000 :=
  adaptiveCornerCheck_split box_110000000010010011010000000 false check_1100000000100100110100000000 check_1100000000100100110100000001

private def box_110000000010010011010000001 : RayRectangle := box_11000000001001001101000000.half true true

private theorem check_110000000010010011010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011010000001) (main:=2) ![⟨(54318250618,54318250623),
    (1456134771730,1456134771784),
    (1461730988369,1461730988424)⟩,⟨(8910896887,8910896890),
    (746449779893,746449779931),
    (750941692258,750941692296)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9232524031511,9232524031519),
    (9708494371681,9708494371689),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001101000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000000 :=
  adaptiveCornerCheck_split box_11000000001001001101000000 true check_110000000010010011010000000 check_110000000010010011010000001

private def box_11000000001001001101000001 : RayRectangle := box_1100000000100100110100000.half false true

private theorem check_11000000001001001101000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001101000001) (main:=2) ![⟨(54883872640,54883872645),
    (1461730988369,1461730988424),
    (1467312044798,1467312044852)⟩,⟨(8838577715,8838577718),
    (741938606226,741938606264),
    (750941692258,750941692296)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9229706319171,9229706319179),
    (9707035869413,9707035869421),
    (9709952718505,9709952718513)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100000 :=
  adaptiveCornerCheck_split box_1100000000100100110100000 false check_11000000001001001101000000 check_11000000001001001101000001

private def box_1100000000100100110100001 : RayRectangle := box_110000000010010011010000.half true true

private theorem check_1100000000100100110100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100110100001) (main:=2) ![(337/65536:ℚ), (881/1048576:ℚ), (1:ℚ)] ![(727/131072:ℚ), (245/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010000 :=
  adaptiveCornerCheck_split box_110000000010010011010000 true check_1100000000100100110100000 check_1100000000100100110100001

private def box_110000000010010011010001 : RayRectangle := box_11000000001001001101000.half false true

private theorem check_110000000010010011010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010011010001) (main:=2) ![(2753/524288:ℚ), (213/262144:ℚ), (1:ℚ)] ![(371/65536:ℚ), (245/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000 :=
  adaptiveCornerCheck_split box_11000000001001001101000 false check_110000000010010011010000 check_110000000010010011010001

private def box_11000000001001001101001 : RayRectangle := box_1100000000100100110100.half true true

private theorem check_11000000001001001101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001101001) (main:=2) ![(337/65536:ℚ), (455/524288:ℚ), (1:ℚ)] ![(371/65536:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100 :=
  adaptiveCornerCheck_split box_1100000000100100110100 true check_11000000001001001101000 check_11000000001001001101001

private def box_1100000000100100110101 : RayRectangle := box_110000000010010011010.half false true

private theorem check_1100000000100100110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100110101) (main:=2) ![(5621/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010 :=
  adaptiveCornerCheck_split box_110000000010010011010 false check_1100000000100100110100 check_1100000000100100110101

private def box_110000000010010011011 : RayRectangle := box_11000000001001001101.half true true

private theorem check_110000000010010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010011011) (main:=2) ![(337/65536:ℚ), (969/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101 :=
  adaptiveCornerCheck_split box_11000000001001001101 true check_110000000010010011010 check_110000000010010011011

private theorem check_1100000000100100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110 :=
  adaptiveCornerCheck_split box_1100000000100100110 false check_11000000001001001100 check_11000000001001001101

private def box_1100000000100100111 : RayRectangle := box_110000000010010011.half true true

private theorem check_1100000000100100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100111) (main:=2) ![⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(12383630803,12383630807),
    (811950084490,811950084530),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9192167164712,9192167164720),
    (9676371313717,9676371313726),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011 :=
  adaptiveCornerCheck_split box_110000000010010011 true check_1100000000100100110 check_1100000000100100111

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((9/256:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) (hy : ((3/256:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_110000000010010011.horizontal.Contains x := hx
  have hY : box_110000000010010011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_110000000010010011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG0RationalPack440Bin1P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG0RationalPack440Bin1P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def box_11000000001000 : RayRectangle := ⟨⟨(1/32:ℚ),(1/16:ℚ)⟩,⟨(0:ℚ),(1/128:ℚ)⟩⟩

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def box_1100000000100000 : RayRectangle := box_110000000010000.half true false

private def box_11000000001000000 : RayRectangle := box_1100000000100000.half false false

private def pw0 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33120517/33554432:ℚ) (9795814421133,9795814421137) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (433915/33554432:ℚ) (10163507804,10163507808) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1482491/33554432:ℚ) (71245862447,71245862452) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32071941/33554432:ℚ) (9308842233978,9308842233986) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33193103/33554432:ℚ) (9829862569917,9829862569921) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (492401/33554432:ℚ) (12418829717,12418829720) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1409905/33554432:ℚ) (65796676187,65796676192) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (32013455/33554432:ℚ) (9281951071348,9281951071356) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16627025/16777216:ℚ) (9858484836785,9858484836789) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (150191/16777216:ℚ) (5673830556,5673830559) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (805551/16777216:ℚ) (81287895988,81287895994) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (15971665/16777216:ℚ) (9249746303135,9249746303143) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (33388565/33554432:ℚ) (9921765141446,9921765141449) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (296939/33554432:ℚ) (5571100446,5571100449) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1476587/33554432:ℚ) (70796676168,70796676174) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (31946773/33554432:ℚ) (9251326529627,9251326529635) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw20.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw21.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw21 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_11000000001000000 : Fin 3 → ℚ := ![(-2461/131072:ℚ), (120333/32768:ℚ), (-15809169/16777216:ℚ)]

private def mixed_11000000001000000 : ℚ := (-61929/512:ℚ)

private def form_11000000001000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000000 mixed_11000000001000000

private theorem check_11000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000000) (cross:=mixed_11000000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000000) (ps:=profiles) box_11000000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_11000000001000001 : RayRectangle := box_1100000000100000.half false true

private def pw25 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16712327/16777216:ℚ) (9938768013338,9938768013341) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (64889/16777216:ℚ) (1500377688,1500377691) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (851321/16777216:ℚ) (88728975437,88728975443) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (15925895/16777216:ℚ) (9207768933089,9207768933097) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw25,pw1,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (8378291/8388608:ℚ) (9980513840916,9980513840919) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (43085/8388608:ℚ) (2352037391,2352037394) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (403533/8388608:ℚ) (81530335405,81530335411) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (7952307/8388608:ℚ) (9188275344854,9188275344863) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw25,pw6,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw34.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000001 : Fin 3 → ℚ := ![(-9883/32768:ℚ), (-74751/16384:ℚ), (-7811907/8388608:ℚ)]

private def mixed_11000000001000001 : ℚ := (46005/512:ℚ)

private def form_11000000001000001 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000001 mixed_11000000001000001

private theorem check_11000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000001) (cross:=mixed_11000000001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000001) (ps:=profiles) box_11000000001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_1100000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000 :=
  adaptiveCornerCheck_split box_1100000000100000 false check_11000000001000000 check_11000000001000001

private def box_1100000000100001 : RayRectangle := box_110000000010000.half true true

private def box_11000000001000010 : RayRectangle := box_1100000000100001.half false false

private def pw35 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (33282693/33554432:ℚ) (9871946927256,9871946927260) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (533883/33554432:ℚ) (14117438776,14117438780) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1320315/33554432:ℚ) (59294312692,59294312697) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (31971973/33554432:ℚ) (9262895553602,9262895553609) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (4187605/4194304:ℚ) (9974697344902,9974697344905) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (39467/4194304:ℚ) (6140321543,6140321547) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (170539/4194304:ℚ) (62456377329,62456377334) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3990997/4194304:ℚ) (9242700522830,9242700522838) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw11,pw35,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000010 : Fin 3 → ℚ := ![(-41705/131072:ℚ), (33343/32768:ℚ), (-15635189/16777216:ℚ)]

private def mixed_11000000001000010 : ℚ := (-22685/512:ℚ)

private def form_11000000001000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000010 mixed_11000000001000010

private theorem check_11000000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000010) (cross:=mixed_11000000001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000010) (ps:=profiles) box_11000000001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_11000000001000011 : RayRectangle := box_1100000000100001.half false true

private def box_110000000010000110 : RayRectangle := box_11000000001000011.half false false

private def box_1100000000100001100 : RayRectangle := box_110000000010000110.half true false

private def pw45 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33456347/33554432:ℚ) (9953708625259,9953708625262) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (294693/33554432:ℚ) (5504459733,5504459737) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1408805/33554432:ℚ) (65715331975,65715331980) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (31949019/33554432:ℚ) (9252357425230,9252357425238) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw11,pw45,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (33469435/33554432:ℚ) (9959880944309,9959880944313) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (216069/33554432:ℚ) (3365872344,3365872347) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (1526789/33554432:ℚ) (74649429867,74649429872) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (31896571/33554432:ℚ) (9228295289239,9228295289247) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw50,pw6,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (33510557/33554432:ℚ) (9979283323936,9979283323939) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (240483/33554432:ℚ) (3988279526,3988279529) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1485667/33554432:ℚ) (71487931365,71487931370) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (31872157/33554432:ℚ) (9217102503992,9217102504000) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw50,pw45,![pw55,pw56,pw57,pw58]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw34.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw44.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100001100 : Fin 3 → ℚ := ![(-34327/32768:ℚ), (-150807/16384:ℚ), (-15133885/16777216:ℚ)]

private def mixed_1100000000100001100 : ℚ := (6665/32:ℚ)

private def form_1100000000100001100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100001100 mixed_1100000000100001100

private theorem check_1100000000100001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100001100) (cross:=mixed_1100000000100001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100001100) (ps:=profiles) box_1100000000100001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1100000000100001101 : RayRectangle := box_110000000010000110.half true true

private def box_11000000001000011010 : RayRectangle := box_1100000000100001101.half false false

private def pw60 := cornerPower qLo qHi (21/512:ℚ) (63325220020,63325220025) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (33486679/33554432:ℚ) (9968015394543,9968015394546) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (264361/33554432:ℚ) (4633916034,4633916038) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (1444009/33554432:ℚ) (68337005480,68337005485) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (31913815/33554432:ℚ) (9236203953734,9236203953742) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw60,pw45,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (16763103/16777216:ℚ) (9986670570567,9986670570571) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (145185/16777216:ℚ) (5377027905,5377027908) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (702241/16777216:ℚ) (65396009174,65396009179) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (15943903/16777216:ℚ) (9224276331037,9224276331045) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw60,pw35,![pw65,pw66,pw67,pw68]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (21/512:ℚ) pw34.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((21/512:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (1/128:ℚ) pw69.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000011010 : Fin 3 → ℚ := ![(-6231/16384:ℚ), (-111045/32768:ℚ), (-3910263/4194304:ℚ)]

private def mixed_11000000001000011010 : ℚ := (2483/32:ℚ)

private def form_11000000001000011010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000011010 mixed_11000000001000011010

private theorem check_11000000001000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000011010) (cross:=mixed_11000000001000011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000011010) (ps:=profiles) box_11000000001000011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt7 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11000000001000011011 : RayRectangle := box_1100000000100001101.half false true

private def pw70 := cornerPower qLo qHi (33550853/33554432:ℚ) (9998309491925,9998309491928) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (265723/33554432:ℚ) (4671812643,4671812646) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (1445371/33554432:ℚ) (68439193955,68439193961) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (31846917/33554432:ℚ) (9205536304213,9205536304221) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw50,pw35,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower (2-qHi) (2-qLo) (512/21:ℚ) (37642463667189,37642463668473) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (21/512:ℚ) (11/256:ℚ) pw74.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((21/512:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(21/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000011011 : Fin 3 → ℚ := ![(11197/32768:ℚ), (4695/16384:ℚ), (-16137891/16777216:ℚ)]

private def mixed_11000000001000011011 : ℚ := (-769/64:ℚ)

private def form_11000000001000011011 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000011011 mixed_11000000001000011011

private theorem check_11000000001000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000011011) (cross:=mixed_11000000001000011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000011011) (ps:=profiles) box_11000000001000011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1100000000100001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001101 :=
  adaptiveCornerCheck_split box_1100000000100001101 false check_11000000001000011010 check_11000000001000011011

private theorem check_110000000010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000110 :=
  adaptiveCornerCheck_split box_110000000010000110 true check_1100000000100001100 check_1100000000100001101

private def box_110000000010000111 : RayRectangle := box_11000000001000011.half false true

private def box_1100000000100001110 : RayRectangle := box_110000000010000111.half true false

private def box_11000000001000011100 : RayRectangle := box_1100000000100001110.half false false

private def pw75 := cornerPower qLo qHi (23/512:ℚ) (73146957020,73146957025) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33491715/33554432:ℚ) (9970391471135,9970391471138) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (193789/33554432:ℚ) (2832611530,2832611533) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1570045/33554432:ℚ) (78029166621,78029166626) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (31853315/33554432:ℚ) (9208467672895,9208467672903) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw75,pw6,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (33533667/33554432:ℚ) (9990193310745,9990193310748) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (217373/33554432:ℚ) (3398125116,3398125119) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1528093/33554432:ℚ) (74750506907,74750506912) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31829731/33554432:ℚ) (9197663908063,9197663908071) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw75,pw45,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower (2-qHi) (2-qLo) (256/11:ℚ) (36922651151188,36922651152430) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (11/256:ℚ) (23/512:ℚ) pw84.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((11/256:ℚ):ℝ) ((23/512:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(11/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000011100 : Fin 3 → ℚ := ![(3037/8192:ℚ), (4953/16384:ℚ), (-16156335/16777216:ℚ)]

private def mixed_11000000001000011100 : ℚ := (-415/32:ℚ)

private def form_11000000001000011100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000011100 mixed_11000000001000011100

private theorem check_11000000001000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000011100) (cross:=mixed_11000000001000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000011100) (ps:=profiles) box_11000000001000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000000001000011101 : RayRectangle := box_1100000000100001110.half false true

private def box_110000000010000111010 : RayRectangle := box_11000000001000011101.half true false

private def pw85 := cornerPower qLo qHi (5/1024:ℚ) (2170844415,2170844418) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33512801/33554432:ℚ) (9980342499753,9980342499756) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (205471/33554432:ℚ) (3107985649,3107985652) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1548959/33554432:ℚ) (76374747417,76374747422) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31841633/33554432:ℚ) (9203115596115,9203115596123) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw75,pw85,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (16767343/16777216:ℚ) (9990674471148,9990674471151) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (91793/16777216:ℚ) (2599901792,2599901795) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (796305/16777216:ℚ) (79814080945,79814080950) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (15898991/16777216:ℚ) (9183127173071,9183127173079) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw25,pw85,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower (2-qHi) (2-qLo) (512/23:ℚ) (36247704917512,36247704918714) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (23/512:ℚ) (3/64:ℚ) pw94.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((23/512:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(23/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (5/1024:ℚ) pw44.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((5/1024:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010000111010 : Fin 3 → ℚ := ![(13063/32768:ℚ), (2663/8192:ℚ), (-4044235/4194304:ℚ)]

private def mixed_110000000010000111010 : ℚ := (-109/8:ℚ)

private def form_110000000010000111010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000111010 mixed_110000000010000111010

private theorem check_110000000010000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000111010) (cross:=mixed_110000000010000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000111010) (ps:=profiles) box_110000000010000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt5 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110000000010000111011 : RayRectangle := box_11000000001000011101.half true true

private def box_1100000000100001110110 : RayRectangle := box_110000000010000111011.half false false

private def pw96 := cornerPower qLo qHi (47/1024:ℚ) (75683264261,75683264266) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33523847/33554432:ℚ) (9985556854951,9985556854954) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (194425/33554432:ℚ) (2847360120,2847360123) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (1570681/33554432:ℚ) (78079270624,78079270629) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (31819911/33554432:ℚ) (9193166773788,9193166773796) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw96,pw85,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (33544925/33554432:ℚ) (9995509687137,9995509687140) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (206115/33554432:ℚ) (3123439300,3123439303) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1549603/33554432:ℚ) (76425082122,76425082127) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (31808221/33554432:ℚ) (9187814318967,9187814318975) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw96,pw45,![pw101,pw102,pw103,pw104]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (23/512:ℚ) (47/1024:ℚ) pw94.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((23/512:ℚ):ℝ) ((47/1024:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(23/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (1024/5:ℚ) (91051814181531,91051814186700) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (5/1024:ℚ) (3/512:ℚ) pw105.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((5/1024:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(5/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100001110110 : Fin 3 → ℚ := ![(3199/8192:ℚ), (2635/8192:ℚ), (-16171899/16777216:ℚ)]

private def mixed_1100000000100001110110 : ℚ := (-53/4:ℚ)

private def form_1100000000100001110110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100001110110 mixed_1100000000100001110110

private theorem check_1100000000100001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100001110110) (cross:=mixed_1100000000100001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100001110110) (ps:=profiles) box_1100000000100001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt15 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1100000000100001110111 : RayRectangle := box_110000000010000111011.half false true

private theorem check_1100000000100001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100001110111) (main:=2) ![(947/131072:ℚ), (105/524288:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (307/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111011 :=
  adaptiveCornerCheck_split box_110000000010000111011 false check_1100000000100001110110 check_1100000000100001110111

private theorem check_11000000001000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011101 :=
  adaptiveCornerCheck_split box_11000000001000011101 true check_110000000010000111010 check_110000000010000111011

private theorem check_1100000000100001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001110 :=
  adaptiveCornerCheck_split box_1100000000100001110 false check_11000000001000011100 check_11000000001000011101

private def box_1100000000100001111 : RayRectangle := box_110000000010000111.half true true

private def box_11000000001000011110 : RayRectangle := box_1100000000100001111.half false false

private def box_110000000010000111100 : RayRectangle := box_11000000001000011110.half true false

private def box_1100000000100001111000 : RayRectangle := box_110000000010000111100.half false false

private def pw106 := cornerPower qLo qHi (7/1024:ℚ) (3700293352,3700293355) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33530807/33554432:ℚ) (9988842896422,9988842896425) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (253001/33554432:ℚ) (4322298593,4322298596) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1465417/33554432:ℚ) (69949715932,69949715937) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (31859639/33554432:ℚ) (9211365475519,9211365475527) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw50,pw106,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (45/1024:ℚ) (70642700489,70642700495) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16761105/16777216:ℚ) (9984784032185,9984784032188) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (114415/16777216:ℚ) (3686342612,3686342615) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (753391/16777216:ℚ) (73104966223,73104966228) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (15925521/16777216:ℚ) (9207426214094,9207426214102) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw111,pw45,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (16771329/16777216:ℚ) (9994439055565,9994439055568) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (120575/16777216:ℚ) (4005826331,4005826335) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (743167/16777216:ℚ) (71538807381,71538807386) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (15919361/16777216:ℚ) (9201782108064,9201782108072) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw111,pw106,![pw116,pw117,pw118,pw119]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (11/256:ℚ) (45/1024:ℚ) pw84.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((11/256:ℚ):ℝ) ((45/1024:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(11/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (7/1024:ℚ) pw69.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((7/1024:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100001111000 : Fin 3 → ℚ := ![(5919/16384:ℚ), (2423/8192:ℚ), (-16151381/16777216:ℚ)]

private def mixed_1100000000100001111000 : ℚ := (-99/8:ℚ)

private def form_1100000000100001111000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100001111000 mixed_1100000000100001111000

private theorem check_1100000000100001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100001111000) (cross:=mixed_1100000000100001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100001111000) (ps:=profiles) box_1100000000100001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1100000000100001111001 : RayRectangle := box_110000000010000111100.half false true

private def box_11000000001000011110010 : RayRectangle := box_1100000000100001111001.half true false

private def pw120 := cornerPower qLo qHi (13/2048:ℚ) (3290217737,3290217740) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8383115/8388608:ℚ) (9989623389910,9989623389913) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (58741/8388608:ℚ) (3844185413,3844185416) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (374133/8388608:ℚ) (72318330702,72318330708) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (7961227/8388608:ℚ) (9204615912681,9204615912690) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw111,pw120,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (33544019/33554432:ℚ) (9995081807245,9995081807248) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (223405/33554432:ℚ) (3548789777,3548789780) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1517741/33554432:ℚ) (73949483079,73949483084) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31823699/33554432:ℚ) (9194901417400,9194901417408) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw75,pw120,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower (2-qHi) (2-qLo) (1024/45:ℚ) (36579871757868,36579871759089) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (45/1024:ℚ) (23/512:ℚ) pw129.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((45/1024:ℚ):ℝ) ((23/512:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(45/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (13/2048:ℚ) pw69.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((13/2048:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000011110010 : Fin 3 → ℚ := ![(6151/16384:ℚ), (633/2048:ℚ), (-16161509/16777216:ℚ)]

private def mixed_11000000001000011110010 : ℚ := (-51/4:ℚ)

private def form_11000000001000011110010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000011110010 mixed_11000000001000011110010

private theorem check_11000000001000011110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000011110010) (cross:=mixed_11000000001000011110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000011110010) (ps:=profiles) box_11000000001000011110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt15 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11000000001000011110011 : RayRectangle := box_1100000000100001111001.half true true

private theorem check_11000000001000011110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011110011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001000011110011) (main:=2) ![(7067/1048576:ℚ), (319/1048576:ℚ), (1:ℚ)] ![(7709/1048576:ℚ), (49/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001111001 :=
  adaptiveCornerCheck_split box_1100000000100001111001 true check_11000000001000011110010 check_11000000001000011110011

private theorem check_110000000010000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111100 :=
  adaptiveCornerCheck_split box_110000000010000111100 false check_1100000000100001111000 check_1100000000100001111001

private def box_110000000010000111101 : RayRectangle := box_11000000001000011110.half true true

private theorem check_110000000010000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010000111101) (main:=2) ![⟨(70642700489,70642700495),
    (1586520166651,1586520166707),
    (1628314869340,1628314869397)⟩,⟨(4127876933,4127876937),
    (541300056326,541300056358),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9199670477971,9199670477979),
    (9688061168717,9688061168726),
    (9705577211643,9705577211652)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011110 :=
  adaptiveCornerCheck_split box_11000000001000011110 true check_110000000010000111100 check_110000000010000111101

private def box_11000000001000011111 : RayRectangle := box_1100000000100001111.half false true

private theorem check_11000000001000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001000011111) (main:=2) ![(915/131072:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001111 :=
  adaptiveCornerCheck_split box_1100000000100001111 false check_11000000001000011110 check_11000000001000011111

private theorem check_110000000010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111 :=
  adaptiveCornerCheck_split box_110000000010000111 true check_1100000000100001110 check_1100000000100001111

private theorem check_11000000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011 :=
  adaptiveCornerCheck_split box_11000000001000011 false check_110000000010000110 check_110000000010000111

private theorem check_1100000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001 :=
  adaptiveCornerCheck_split box_1100000000100001 false check_11000000001000010 check_11000000001000011

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_split box_110000000010000 true check_1100000000100000 check_1100000000100001

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private def box_1100000000100010 : RayRectangle := box_110000000010001.half true false

private def box_11000000001000100 : RayRectangle := box_1100000000100010.half false false

private def box_110000000010001000 : RayRectangle := box_11000000001000100.half true false

private def box_1100000000100010000 : RayRectangle := box_110000000010001000.half true false

private def pw131 := cornerPower qLo qHi (33447157/33554432:ℚ) (9949375452419,9949375452423) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (140043/33554432:ℚ) (1692777892,1692777895) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1680139/33554432:ℚ) (86877506691,86877506697) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (31841525/33554432:ℚ) (9203066121564,9203066121572) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw25,pw59,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33492811/33554432:ℚ) (9970908611605,9970908611608) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (61621/33554432:ℚ) (460796397,460796400) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1896629/33554432:ℚ) (105277435010,105277435016) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (31657803/33554432:ℚ) (9119045725528,9119045725537) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw135,pw1,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (16758779/16777216:ℚ) (9982587957515,9982587957518) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (34821/16777216:ℚ) (559419929,559419932) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (935941/16777216:ℚ) (103108578158,103108578164) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (15824891/16777216:ℚ) (9115384015551,9115384015559) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw135,pw59,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw144.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/1024:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100010000 : Fin 3 → ℚ := ![(62915/131072:ℚ), (7345/16384:ℚ), (-507453/524288:ℚ)]

private def mixed_1100000000100010000 : ℚ := (-561/32:ℚ)

private def form_1100000000100010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100010000 mixed_1100000000100010000

private theorem check_1100000000100010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100010000) (cross:=mixed_1100000000100010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100010000) (ps:=profiles) box_1100000000100010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100000000100010001 : RayRectangle := box_110000000010001000.half true true

private def pw145 := cornerPower qLo qHi (16734703/16777216:ℚ) (9959867266308,9959867266311) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (75281/16777216:ℚ) (1898686841,1898686845) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (828945/16777216:ℚ) (85061141522,85061141528) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (15915503/16777216:ℚ) (9198247862324,9198247862332) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw25,pw21,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (33541973/33554432:ℚ) (9994115560307,9994115560310) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (77995/33554432:ℚ) (669438986,669438989) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (1847467/33554432:ℚ) (100985191407,100985191413) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (31641429/33554432:ℚ) (9111571319426,9111571319435) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw135,pw21,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower (2-qHi) (2-qLo) (1024:ℚ) (177577266337523,177577266350649) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/1024:ℚ) (1/512:ℚ) pw153.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/1024:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(1/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100010001 : Fin 3 → ℚ := ![(62837/131072:ℚ), (7131/16384:ℚ), (-8119141/8388608:ℚ)]

private def mixed_1100000000100010001 : ℚ := (-1083/64:ℚ)

private def form_1100000000100010001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100010001 mixed_1100000000100010001

private theorem check_1100000000100010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100010001) (cross:=mixed_1100000000100010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100010001) (ps:=profiles) box_1100000000100010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110000000010001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001000 :=
  adaptiveCornerCheck_split box_110000000010001000 true check_1100000000100010000 check_1100000000100010001

private def box_110000000010001001 : RayRectangle := box_11000000001000100.half true true

private def box_1100000000100010010 : RayRectangle := box_110000000010001001.half false false

private def box_11000000001000100100 : RayRectangle := box_1100000000100010010.half true false

private def pw154 := cornerPower qLo qHi (3/1024:ℚ) (966065892,966065895) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (16745703/16777216:ℚ) (9970245673284,9970245673287) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (80665/16777216:ℚ) (2118370077,2118370080) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (817945/16777216:ℚ) (83279069768,83279069774) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (15910119/16777216:ℚ) (9193316512547,9193316512555) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw25,pw154,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (13/256:ℚ) (88835878933,88835878939) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33507715/33554432:ℚ) (9977941949583,9977941949586) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (112253/33554432:ℚ) (1192183244,1192183247) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1750653/33554432:ℚ) (92727090080,92727090086) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (31738243/33554432:ℚ) (9155797828693,9155797828702) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw159,pw21,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (33530703/33554432:ℚ) (9988793791716,9988793791719) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (122033/33554432:ℚ) (1360956968,1360956971) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1727665/33554432:ℚ) (90804651294,90804651300) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (31728463/33554432:ℚ) (9151326547173,9151326547182) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw159,pw154,![pw164,pw165,pw166,pw167]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (13/256:ℚ) pw144.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((13/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (3/1024:ℚ) pw168.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((3/1024:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000100100 : Fin 3 → ℚ := ![(29203/65536:ℚ), (195/512:ℚ), (-8106097/8388608:ℚ)]

private def mixed_11000000001000100100 : ℚ := (-247/16:ℚ)

private def form_11000000001000100100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000100100 mixed_11000000001000100100

private theorem check_11000000001000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000100100) (cross:=mixed_11000000001000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000100100) (ps:=profiles) box_11000000001000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_11000000001000100101 : RayRectangle := box_1100000000100010010.half true true

private def box_110000000010001001010 : RayRectangle := box_11000000001000100101.half false false

private def pw169 := cornerPower qLo qHi (25/512:ℚ) (83481683694,83481683700) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1047235/1048576:ℚ) (9979737858209,9979737858212) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (4413/1048576:ℚ) (1715305599,1715305603) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (52541/1048576:ℚ) (86973660790,86973660796) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (992963/1048576:ℚ) (9172525643649,9172525643657) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw169,pw154,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (16766873/16777216:ℚ) (9990230613355,9990230613359) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (75879/16777216:ℚ) (1922647286,1922647290) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (829543/16777216:ℚ) (85158420115,85158420121) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (15882137/16777216:ℚ) (9167702771525,9167702771533) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw169,pw6,![pw174,pw175,pw176,pw177]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (25/512:ℚ) pw144.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((25/512:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (1024/3:ℚ) (112554834485411,112554834492413) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/1024:ℚ) (1/256:ℚ) pw178.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/1024:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(3/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010001001010 : Fin 3 → ℚ := ![(7029/16384:ℚ), (2929/8192:ℚ), (-4049969/4194304:ℚ)]

private def mixed_110000000010001001010 : ℚ := (-117/8:ℚ)

private def form_110000000010001001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010001001010 mixed_110000000010001001010

private theorem check_110000000010001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010001001010) (cross:=mixed_110000000010001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010001001010) (ps:=profiles) box_110000000010001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt5 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110000000010001001011 : RayRectangle := box_11000000001000100101.half false true

private theorem check_110000000010001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001001011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010001001011) (main:=2) ![(8365/1048576:ℚ), (23/262144:ℚ), (1:ℚ)] ![(9361/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000100101 :=
  adaptiveCornerCheck_split box_11000000001000100101 false check_110000000010001001010 check_110000000010001001011

private theorem check_1100000000100010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010010 :=
  adaptiveCornerCheck_split box_1100000000100010010 true check_11000000001000100100 check_11000000001000100101

private def box_1100000000100010011 : RayRectangle := box_110000000010001001.half false true

private theorem check_1100000000100010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100010011) (main:=2) ![(4453/524288:ℚ), (3/65536:ℚ), (1:ℚ)] ![(5263/524288:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001001 :=
  adaptiveCornerCheck_split box_110000000010001001 false check_1100000000100010010 check_1100000000100010011

private theorem check_11000000001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000100 :=
  adaptiveCornerCheck_split box_11000000001000100 true check_110000000010001000 check_110000000010001001

private def box_11000000001000101 : RayRectangle := box_1100000000100010.half false true

private theorem check_11000000001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001000101) (main:=2) ![(2507/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010 :=
  adaptiveCornerCheck_split box_1100000000100010 false check_11000000001000100 check_11000000001000101

private def box_1100000000100011 : RayRectangle := box_110000000010001.half true true

private theorem check_1100000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100011) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9057494418250,9057494418259),
    (9582488958570,9582488958580),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_split box_110000000010001 true check_1100000000100010 check_1100000000100011

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/128:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11000000001000.horizontal.Contains x := hx
  have hY : box_11000000001000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11000000001000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG0RationalPack440Bin1P1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG0RationalPack440Bin1P2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def box_110000001 : RayRectangle := ⟨⟨(1/16:ℚ),(1/8:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩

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
  adaptiveCornerCheck_omitted_rational (r:=box_1100000011) (main:=2) ![(97/8192:ℚ), (97/8192:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/16:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_110000001.horizontal.Contains x := hx
  have hY : box_110000001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_110000001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG0RationalPack440Bin1P2
end

open HlawkaSchatten.Threshold

private theorem HlawkaHighG0RationalPack440Bin1Verified (x y : ℝ) (hr : ((((9/256:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((3/256:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/128:ℚ):ℝ))) ∨
      ((((1/16:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)))) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (HlawkaHighG0RationalPack440Bin1P0.weights j i:ℝ))
      (fun k => (HlawkaHighG0RationalPack440Bin1P0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  rcases hr with hr | hr | hr
  · exact HlawkaHighG0RationalPack440Bin1P0.verified x y hr.1 hr.2
  · exact HlawkaHighG0RationalPack440Bin1P1.verified x y hr.1 hr.2
  · exact HlawkaHighG0RationalPack440Bin1P2.verified x y hr.1 hr.2

theorem solution :
    ∀ x y : ℝ,
      (((((9/256:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((3/256:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/128:ℚ):ℝ))) ∨
      ((((1/16:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  obtain ⟨h,H⟩ := HlawkaHighG0RationalPack440Bin1Verified x y hr
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj

#print axioms solution
