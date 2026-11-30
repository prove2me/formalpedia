-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:59:04.359326+00:00
-- url     : https://prove2.me/submissions/c5c2bc3d-0198-4cb8-b80c-08c979514d5b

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

namespace HlawkaExplicitZeroBox010110Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)],![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)]⟩,
  ⟨![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)],![(320331577513/768000000000:ℚ), (320331577513/768000000000:ℚ), (63668422487/384000000000:ℚ)]⟩,
  ⟨![(19/120:ℚ), (499/1200:ℚ), (511/1200:ℚ), (0:ℚ)],![(511/1200:ℚ), (499/1200:ℚ), (19/120:ℚ)]⟩,
  ⟨![(627/4000:ℚ), (16467/40000:ℚ), (16863/40000:ℚ), (1/100:ℚ)],![(40460121746951/96000000000000:ℚ), (39622177972859/96000000000000:ℚ), (1591770028019/9600000000000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)],![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)],![(2650381079237/6144000000000:ℚ), (2650381079237/6144000000000:ℚ), (421618920763/3072000000000:ℚ)]⟩,
  ⟨![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)]⟩,
  ⟨![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (6127689/33554432:ℚ) (675428539118,675428539134) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (10649527/33554432:ℚ) (1621898483543,1621898483566) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (56459337/33554432:ℚ) (22812829214252,22812829214382) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3185081/8388608:ℚ) (2154831135504,2154831135530) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (5203527/8388608:ℚ) (4691279600837,4691279600864) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (11573689/8388608:ℚ) (16655170472528,16655170472588) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (21268341/33554432:ℚ) (4854579602670,4854579602696) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4491125/33554432:ℚ) (412764249377,412764249389) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (12286091/33554432:ℚ) (2034340019058,2034340019083) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (38045557/33554432:ℚ) (12202986522011,12202986522030) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-737759/16777216:ℚ), (-139409/8388608:ℚ), (-6509571/8388608:ℚ)]

private def mixed_000 : ℚ := (-2374323/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (12603231/33554432:ℚ) (2118196152168,2118196152194) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (20951201/33554432:ℚ) (4740348110108,4740348110134) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (46157663/33554432:ℚ) (16577066147615,16577066147674) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw21,pw23]⟩

private def pw24 := cornerPower qLo qHi (15997439/33554432:ℚ) (3091138532877,3091138532904) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (779777/33554432:ℚ) (25734800450,25734800454) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49551871/33554432:ℚ) (18550271222135,18550271222215) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (10600357/16777216:ℚ) (4830136695168,4830136695194) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6176859/16777216:ℚ) (2052116550090,2052116550114) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2211749/16777216:ℚ) (402956596292,402956596303) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (18988965/16777216:ℚ) (12168624762226,12168624762245) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/27:ℚ) (8047950734647,8047950734695) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(-208875/8388608:ℚ), (34825/65536:ℚ), (-13020981/16777216:ℚ)]

private def mixed_0010 : ℚ := (1272267/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw19,pw18,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw32 := cornerPower qLo qHi (35675/65536:ℚ) (3814047744323,3814047744350) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (13477/65536:ℚ) (815286656945,815286656962) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (2907/65536:ℚ) (71695256550,71695256556) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (84827/65536:ℚ) (15052258537286,15052258537331) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (6558285/8388608:ℚ) (6769679676423,6769679676444) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (266829/8388608:ℚ) (42324029843,42324029847) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1830323/8388608:ℚ) (895535413582,895535413599) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (8655437/8388608:ℚ) (10508822643367,10508822643373) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw41.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1137785/4194304:ℚ), (-770495/4194304:ℚ), (-14420723/16777216:ℚ)]

private def mixed_00110 : ℚ := (-1348319/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw44,pw45] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw46 := cornerPower qLo qHi (24069781/33554432:ℚ) (5906431508278,5906431508302) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1096043/33554432:ℚ) (44143714802,44143714806) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (40846997/33554432:ℚ) (13657525829570,13657525829601) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw46,pw47,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (26205333/33554432:ℚ) (6758309785809,6758309785830) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7349099/33554432:ℚ) (900932384649,900932384667) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1039509/33554432:ℚ) (40589694959,40589694964) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (34593941/33554432:ℚ) (10495448186448,10495448186455) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(-810315/4194304:ℚ), (1429157/2097152:ℚ), (-451023/524288:ℚ)]

private def mixed_001110 : ℚ := (399781/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw44,pw54,pw55] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def pw56 := cornerPower qLo qHi (32153823/33554432:ℚ) (9346538811530,9346538811537) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1400609/33554432:ℚ) (65110413908,65110413914) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw56,pw57,pw57,pw56]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(-877093/2097152:ℚ), (-1726379/4194304:ℚ), (-15376607/16777216:ℚ)]

private def mixed_001111 : ℚ := (-3785131/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw41,pw43,pw59] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw60 := cornerPower qLo qHi (9676627/16777216:ℚ) (4180232798578,4180232798605) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15489197/16777216:ℚ) (8810814903005,8810814903016) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (18065235/16777216:ℚ) (11243846053222,11243846053234) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw60,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (219015/262144:ℚ) (7520872379357,7520872379374) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (87943/262144:ℚ) (1770887753132,1770887753156) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (174201/262144:ℚ) (5232221845824,5232221845849) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw63,pw64,pw65,pw63]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(367595/2097152:ℚ), (-139409/8388608:ℚ), (-6509571/8388608:ℚ)]

private def mixed_0100 : ℚ := (-152649/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw68,pw69] (by decide +kernel) (gx:=gap5Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw70 := cornerPower qLo qHi (12210645/16777216:ℚ) (6043726856378,6043726856401) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (3822037/16777216:ℚ) (958915748780,958915748798) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (8760875/16777216:ℚ) (3570814652094,3570814652121) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16404949/16777216:ℚ) (9650604603480,9650604603485) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (29328441/33554432:ℚ) (8078703034209,8078703034224) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (4162617/33554432:ℚ) (365945355366,365945355377) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (12614599/33554432:ℚ) (2121225170342,2121225170367) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw74,pw75,pw76,pw74]⟩

private def gap6Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(1156651/4194304:ℚ), (-770495/4194304:ℚ), (-14420723/16777216:ℚ)]

private def mixed_010100 : ℚ := (3603/65536:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 2 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw41,pw78,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw80 := cornerPower qLo qHi (29360189/33554432:ℚ) (8092568213481,8092568213496) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (61/33554432:ℚ) (7972,7975) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (4194243/33554432:ℚ) (370361833014,370361833025) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33554493/33554432:ℚ) (10000028813708,10000028813711) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw40,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (27599313/33554432:ℚ) (7336912917972,7336912917991) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (2433489/33554432:ℚ) (156279758751,156279758758) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (10149423/33554432:ℚ) (1502849323431,1502849323454) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31793617/33554432:ℚ) (9181129258834,9181129258842) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw40,pw15,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (30430559/33554432:ℚ) (8565135794172,8565135794184) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (1070431/33554432:ℚ) (42519978120,42519978124) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (7318177/33554432:ℚ) (894931578936,894931578954) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw40,pw40,![pw88,pw89,pw90,pw88]⟩

private def pw91 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap7Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw92.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01010100 : Fin 3 → ℚ := ![(1322585/2097152:ℚ), (-1029897/2097152:ℚ), (-7855011/8388608:ℚ)]

private def mixed_01010100 : ℚ := (295803/262144:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 2 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw93,pw94,pw95] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw96 := cornerPower qLo qHi (30983041/33554432:ℚ) (8812909825192,8812909825202) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (474239/33554432:ℚ) (11700689457,11700689460) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (2571391/33554432:ℚ) (170547251479,170547251487) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (33080193/33554432:ℚ) (9776918357796,9776918357800) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw91,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (29823387/33554432:ℚ) (8295854562068,8295854562081) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (463259/33554432:ℚ) (11274232696,11274232699) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (5828197/33554432:ℚ) (623859327649,623859327663) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (31920539/33554432:ℚ) (9239288478408,9239288478416) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw91,pw40,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (31473827/33554432:ℚ) (9035194506588,9035194506597) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16547/33554432:ℚ) (57343007,57343010) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4177757/33554432:ℚ) (368057171846,368057171858) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw91,pw91,![pw104,pw105,pw106,pw104]⟩

private def pw107 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap9Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw108.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0101010100 : Fin 3 → ℚ := ![(265101/524288:ℚ), (-143569/262144:ℚ), (-15828677/16777216:ℚ)]

private def mixed_0101010100 : ℚ := (-6897/16384:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 2 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw109,pw110,pw111] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def pw112 := cornerPower qLo qHi (1954669/2097152:ℚ) (8944762265396,8944762265405) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (11411/2097152:ℚ) (2577267973,2577267976) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (208019/2097152:ℚ) (256712778721,256712778730) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2020205/2097152:ℚ) (9424731318320,9424731318327) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw107,pw91,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (32780467/33554432:ℚ) (9636887586328,9636887586333) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (773965/33554432:ℚ) (25431448904,25431448908) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1822541/33554432:ℚ) (98834232192,98834232198) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (31731891/33554432:ℚ) (9152893689882,9152893689890) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw107,pw7,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw120.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_01010101010 : Fin 3 → ℚ := ![(-25589/131072:ℚ), (-61103/524288:ℚ), (-15376607/16777216:ℚ)]

private def mixed_01010101010 : ℚ := (-334981/32768:ℚ)

private def form_01010101010 : CornerBilinear := cornerBilinearOf 2 shift_01010101010 mixed_01010101010

private theorem check_01010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010) (cross:=mixed_01010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010) (ps:=profiles) box_01010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt11 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw92,pw121] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def pw122 := cornerPower qLo qHi (8288543/8388608:ℚ) (9811595658913,9811595658918) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (100065/8388608:ℚ) (8942746520,8942746523) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (624353/8388608:ℚ) (162836098576,162836098583) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7764255/8388608:ℚ) (8846285174739,8846285174750) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw91,pw7,![pw122,pw123,pw124,pw125]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw109.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101011 : Fin 3 → ℚ := ![(150583/524288:ℚ), (-282605/1048576:ℚ), (-7814773/8388608:ℚ)]

private def mixed_01010101011 : ℚ := (-87291/16384:ℚ)

private def form_01010101011 : CornerBilinear := cornerBilinearOf 2 shift_01010101011 mixed_01010101011

private theorem check_01010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011) (cross:=mixed_01010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011) (ps:=profiles) box_01010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw109,pw92,pw58] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw126 := cornerPower qLo qHi (31865509/33554432:ℚ) (9214055545997,9214055546005) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (408229/33554432:ℚ) (9226581755,9226581758) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5883227/33554432:ℚ) (633221294491,633221294506) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (29768357/33554432:ℚ) (8271605878606,8271605878620) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw40,pw91,![pw126,pw127,pw128,pw129]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw108.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010110 : Fin 3 → ℚ := ![(13631/16384:ℚ), (-408677/524288:ℚ), (-16170859/16777216:ℚ)]

private def mixed_0101010110 : ℚ := (107745/32768:ℚ)

private def form_0101010110 : CornerBilinear := cornerBilinearOf 2 shift_0101010110 mixed_0101010110

private theorem check_0101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010110) (cross:=mixed_0101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010110) (ps:=profiles) box_0101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt18 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw108,pw43,pw58] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def box_01010101110 : RayRectangle := box_0101010111.half true false

private def pw130 := cornerPower qLo qHi (32401511/33554432:ℚ) (9460910492142,9460910492149) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (104345/33554432:ℚ) (1061837349,1061837352) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (3250073/33554432:ℚ) (247215119995,247215120004) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (31352935/33554432:ℚ) (8980251037957,8980251037966) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw91,pw107,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (16327625/16777216:ℚ) (9578607766084,9578607766089) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (74697/16777216:ℚ) (1875394550,1875394553) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (2546743/16777216:ℚ) (503890399455,503890399468) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (14754761/16777216:ℚ) (8157903445792,8157903445806) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw40,pw107,![pw134,pw135,pw136,pw137]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw109.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101110 : Fin 3 → ℚ := ![(233195/262144:ℚ), (-541339/524288:ℚ), (-16436183/16777216:ℚ)]

private def mixed_01010101110 : ℚ := (137943/32768:ℚ)

private def form_01010101110 : CornerBilinear := cornerBilinearOf 2 shift_01010101110 mixed_01010101110

private theorem check_01010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101110) (cross:=mixed_01010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101110) (ps:=profiles) box_01010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw109,pw110,pw58] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01010101111 : RayRectangle := box_0101010111.half true true

private def box_010101011110 : RayRectangle := box_01010101111.half true false

private def pw138 := cornerPower qLo qHi (32794647/33554432:ℚ) (9643495613485,9643495613491) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (235497/33554432:ℚ) (3858015890,3858015893) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2856937/33554432:ℚ) (201525075346,201525075355) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (31221783/33554432:ℚ) (8920784561960,8920784561970) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw91,pw120,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (33083487/33554432:ℚ) (9778461440446,9778461440451) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (53343/33554432:ℚ) (366614051,366614054) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4665249/33554432:ℚ) (438414750012,438414750024) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (29413471/33554432:ℚ) (8115857566836,8115857566850) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw40,pw120,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw147 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw147.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101011110 : Fin 3 → ℚ := ![(724635/1048576:ℚ), (-95891/262144:ℚ), (-8043313/8388608:ℚ)]

private def mixed_010101011110 : ℚ := (-35101/16384:ℚ)

private def form_010101011110 : CornerBilinear := cornerBilinearOf 2 shift_010101011110 mixed_010101011110

private theorem check_010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011110) (cross:=mixed_010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011110) (ps:=profiles) box_010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw109,pw54,pw68] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_010101011111 : RayRectangle := box_01010101111.half true true

private def box_0101010111110 : RayRectangle := box_010101011111.half false false

private def pw148 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (32998837/33554432:ℚ) (9738835465950,9738835465955) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (31307/33554432:ℚ) (157540329,157540332) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (3701323/33554432:ℚ) (303786273196,303786273206) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (30377397/33554432:ℚ) (8541431741346,8541431741358) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw148,pw120,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (16713345/16777216:ℚ) (9939727568919,9939727568922) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (63871/16777216:ℚ) (1463241737,1463241740) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1636735/16777216:ℚ) (250041780429,250041780439) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (15140481/16777216:ℚ) (8498494890692,8498494890704) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw148,pw7,![pw153,pw154,pw155,pw156]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw108.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010111110 : Fin 3 → ℚ := ![(125885/262144:ℚ), (39275/262144:ℚ), (-989495/1048576:ℚ)]

private def mixed_0101010111110 : ℚ := (-8541/1024:ℚ)

private def form_0101010111110 : CornerBilinear := cornerBilinearOf 2 shift_0101010111110 mixed_0101010111110

private theorem check_0101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010111110) (cross:=mixed_0101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010111110) (ps:=profiles) box_0101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt24 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw109,pw92,pw68] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0101010111111 : RayRectangle := box_010101011111.half false true

private theorem check_0101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111111 :=
  adaptiveCornerCheck_omitted (r:=box_0101010111111) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011111 :=
  adaptiveCornerCheck_split box_010101011111 false check_0101010111110 check_0101010111111

private theorem check_01010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101111 :=
  adaptiveCornerCheck_split box_01010101111 true check_010101011110 check_010101011111

private theorem check_0101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111 :=
  adaptiveCornerCheck_split box_0101010111 true check_01010101110 check_01010101111

private theorem check_010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw157 := cornerPower qLo qHi (31770363/33554432:ℚ) (9170488321180,9170488321188) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2410235/33554432:ℚ) (153919427913,153919427920) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (10172677/33554432:ℚ) (1508310441773,1508310441795) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (27576059/33554432:ℚ) (7327117460972,7327117460990) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw40,![pw157,pw158,pw159,pw160]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw92.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010110 : Fin 3 → ℚ := ![(71667/131072:ℚ), (-561709/1048576:ℚ), (-15534109/16777216:ℚ)]

private def mixed_01010110 : ℚ := (97331/65536:ℚ)

private def form_01010110 : CornerBilinear := cornerBilinearOf 2 shift_01010110 mixed_01010110

private theorem check_01010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010110) (cross:=mixed_01010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010110) (ps:=profiles) box_01010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt15 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw92,pw18,pw58] (by decide +kernel) (gx:=gap19Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def pw161 := cornerPower qLo qHi (33063357/33554432:ℚ) (9769032894666,9769032894671) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1606077/33554432:ℚ) (80886418343,80886418348) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (8879683/33554432:ℚ) (1215956529979,1215956529999) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (26771901/33554432:ℚ) (6991359715926,6991359715946) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw91,![pw161,pw162,pw163,pw164]⟩

private def shift_010101110 : Fin 3 → ℚ := ![(260315/524288:ℚ), (-264165/524288:ℚ), (-15467351/16777216:ℚ)]

private def mixed_010101110 : ℚ := (35489/32768:ℚ)

private def form_010101110 : CornerBilinear := cornerBilinearOf 2 shift_010101110 mixed_010101110

private theorem check_010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101110) (cross:=mixed_010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101110) (ps:=profiles) box_010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt25 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw93,pw94,pw68] (by decide +kernel) (gx:=gap19Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_010101111 : RayRectangle := box_01010111.half true true

private def box_0101011110 : RayRectangle := box_010101111.half true false

private theorem check_0101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011110 :=
  adaptiveCornerCheck_omitted (r:=box_0101011110) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8655380965571,8655380965596),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101011111 : RayRectangle := box_010101111.half true true

private theorem check_0101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011111 :=
  adaptiveCornerCheck_omitted (r:=box_0101011111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101111 :=
  adaptiveCornerCheck_split box_010101111 true check_0101011110 check_0101011111

private theorem check_01010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111 :=
  adaptiveCornerCheck_split box_01010111 true check_010101110 check_010101111

private theorem check_0101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw165 := cornerPower qLo qHi (32420423/33554432:ℚ) (9469664324979,9469664324985) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (7254599/33554432:ℚ) (882640033140,882640033157) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (17911225/33554432:ℚ) (3697432283857,3697432283885) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (24031815/33554432:ℚ) (5891672185826,5891672185850) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw165,pw166,pw167,pw168]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw41.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw170 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_010110 : Fin 3 → ℚ := ![(811485/2097152:ℚ), (-1233495/4194304:ℚ), (-7443521/8388608:ℚ)]

private def mixed_010110 : ℚ := (65081/131072:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw169,pw170,pw121] (by decide +kernel) (gx:=gap20Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def box_01011100 : RayRectangle := box_0101110.half false false

private def pw171 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (15429951/16777216:ℚ) (8757459450330,8757459450341) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2847039/16777216:ℚ) (601258759561,601258759576) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (7638721/16777216:ℚ) (2873554943470,2873554943497) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (13332799/16777216:ℚ) (6947411423074,6947411423094) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw171,pw15,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (8304561/8388608:ℚ) (9841665703454,9841665703458) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (964529/8388608:ℚ) (324434080184,324434080194) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (3229775/8388608:ℚ) (2202952321711,2202952321737) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (6207409/8388608:ℚ) (6204679245069,6204679245092) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw171,pw40,![pw176,pw177,pw178,pw179]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw41.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_01011100 : Fin 3 → ℚ := ![(732851/2097152:ℚ), (-255965/1048576:ℚ), (-14706467/16777216:ℚ)]

private def mixed_01011100 : ℚ := (20895/65536:ℚ)

private def form_01011100 : CornerBilinear := cornerBilinearOf 2 shift_01011100 mixed_01011100

private theorem check_01011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011100) (cross:=mixed_01011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011100) (ps:=profiles) box_01011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw110,pw180,pw77] (by decide +kernel) (gx:=gap21Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_01011101 : RayRectangle := box_0101110.half false true

private theorem check_01011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011101 :=
  adaptiveCornerCheck_omitted (r:=box_01011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_split box_0101110 false check_01011100 check_01011101

private def box_0101111 : RayRectangle := box_010111.half true true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def pw181 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (362329/524288:ℚ) (5567575360041,5567575360066) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (555175/524288:ℚ) (10949698015194,10949698015204) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (493401/524288:ℚ) (9082485425431,9082485425440) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw181,pw0,![pw182,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (1955873/2097152:ℚ) (8953496387979,8953496387989) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (907297/2097152:ℚ) (2650105462313,2650105462339) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1714143/2097152:ℚ) (7264144122207,7264144122226) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1431585/2097152:ℚ) (5460004214029,5460004214054) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw181,pw3,![pw185,pw186,pw187,pw188]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw190 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(755005/2097152:ℚ), (-721783/4194304:ℚ), (-7284391/8388608:ℚ)]

private def mixed_01100 : ℚ := (287877/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 2 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw189,pw95,pw190] (by decide +kernel) (gx:=gap22Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def pw191 := cornerPower qLo qHi (27167531/33554432:ℚ) (7155819577353,7155819577372) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (18778923/33554432:ℚ) (3985326475161,3985326475189) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (31552725/33554432:ℚ) (9071119039551,9071119039560) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw181,pw181,![pw191,pw192,pw193,pw191]⟩

private def pw194 := cornerPower qLo qHi (13250889/16777216:ℚ) (6879884669530,6879884669550) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (20303543/16777216:ℚ) (13530604754561,13530604754592) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw194,pw194,pw195,pw194]⟩

private def pw196 := cornerPower qLo qHi (30471413/33554432:ℚ) (8583368384168,8583368384180) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (22082805/33554432:ℚ) (5152514251330,5152514251356) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (36637451/33554432:ℚ) (11494934805672,11494934805685) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw181,![pw196,pw197,pw198,pw197]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw199.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw199.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010 : Fin 3 → ℚ := ![(458471/2097152:ℚ), (189309/4194304:ℚ), (-6246827/8388608:ℚ)]

private def mixed_011010 : ℚ := (1105/131072:ℚ)

private def form_011010 : CornerBilinear := cornerBilinearOf 2 shift_011010 mixed_011010

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010) (cross:=mixed_011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010) (ps:=profiles) box_011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw42,pw59,pw58] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half true false

private def pw200 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (29211041/33554432:ℚ) (8027507661514,8027507661529) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (16628129/33554432:ℚ) (3286507448791,3286507448819) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (29509215/33554432:ℚ) (8157768930261,8157768930275) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (25016737/33554432:ℚ) (6278946813354,6278946813376) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw181,pw200,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (16251581/16777216:ℚ) (9507996997815,9507996997821) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (9960125/16777216:ℚ) (4375998326182,4375998326210) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (17302851/16777216:ℚ) (10501104160004,10501104160010) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw200,![pw205,pw206,pw207,pw206]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw19.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110110 : Fin 3 → ℚ := ![(240247/1048576:ℚ), (18359/2097152:ℚ), (-12951427/16777216:ℚ)]

private def mixed_0110110 : ℚ := (11761/524288:ℚ)

private def form_0110110 : CornerBilinear := cornerBilinearOf 2 shift_0110110 mixed_0110110

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110) (cross:=mixed_0110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110) (ps:=profiles) box_0110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw170,pw190,pw42] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0110111 : RayRectangle := box_011011.half true true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def box_01110000 : RayRectangle := box_0111000.half false false

private def pw208 := cornerPower qLo qHi (30195591/33554432:ℚ) (8460550873671,8460550873684) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (9224071/33554432:ℚ) (1291545862114,1291545862135) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (20136057/33554432:ℚ) (4451375312163,4451375312191) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (26001287/33554432:ℚ) (6675094284312,6675094284333) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw171,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (29661665/33554432:ℚ) (8224667283073,8224667283087) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (12884449/33554432:ℚ) (2193594674961,2193594674987) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (24864287/33554432:ℚ) (6218408941756,6218408941779) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (25467361/33554432:ℚ) (6459151408674,6459151408696) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw200,pw3,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (31803725/33554432:ℚ) (9185756059277,9185756059285) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (10832205/33554432:ℚ) (1666215134359,1666215134383) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (22722227/33554432:ℚ) (5390976488378,5390976488404) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (23415117/33554432:ℚ) (5653845905981,5653845906006) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw200,pw171,![pw216,pw217,pw218,pw219]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw44.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01110000 : Fin 3 → ℚ := ![(547851/2097152:ℚ), (-142963/2097152:ℚ), (-1713273/2097152:ℚ)]

private def mixed_01110000 : ℚ := (19611/262144:ℚ)

private def form_01110000 : CornerBilinear := cornerBilinearOf 2 shift_01110000 mixed_01110000

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110000) (cross:=mixed_01110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110000) (ps:=profiles) box_01110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw18,pw199,pw66] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_01110001 : RayRectangle := box_0111000.half false true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted (r:=box_01110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 false check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw220 := cornerPower qLo qHi (9573751/16777216:ℚ) (4110013741395,4110013741423) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (15592073/16777216:ℚ) (8903746265695,8903746265704) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (17962359/16777216:ℚ) (11142529640517,11142529640528) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw220,pw221,pw220,pw222]⟩

private def pw223 := cornerPower qLo qHi (3486665/4194304:ℚ) (7461175624201,7461175624219) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2804791/4194304:ℚ) (5284609550191,5284609550217) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (1389513/4194304:ℚ) (1735958293114,1735958293138) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw223,pw224,pw225,pw223]⟩

private def shift_1000 : Fin 3 → ℚ := ![(-208875/8388608:ℚ), (1547667/8388608:ℚ), (-13020981/16777216:ℚ)]

private def mixed_1000 : ℚ := (-148335/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 2 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt47 pt6 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw68,pw67,pw69] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw226 := cornerPower qLo qHi (24318013/33554432:ℚ) (6003267310072,6003267310096) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (17625027/33554432:ℚ) (3604231069141,3604231069169) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (7540797/33554432:ℚ) (938462826628,938462826646) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (32706621/33554432:ℚ) (9602501615515,9602501615521) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (14630523/16777216:ℚ) (8049298977406,8049298977421) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (6340997/16777216:ℚ) (2139215436867,2139215436892) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (2047611/16777216:ℚ) (356599257061,356599257072) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw230,pw231,pw232,pw230]⟩

private def shift_100100 : Fin 3 → ℚ := ![(-810315/4194304:ℚ), (1200177/4194304:ℚ), (-451023/524288:ℚ)]

private def mixed_100100 : ℚ := (30793/524288:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt49 pt10 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw41,pw79] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw233 := cornerPower qLo qHi (27533419/33554432:ℚ) (7309168445020,7309168445038) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (10215317/33554432:ℚ) (1518343272113,1518343272135) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (2367595/33554432:ℚ) (149625926107,149625926114) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (31727723/33554432:ℚ) (9150988262153,9150988262162) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw40,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (29359765/33554432:ℚ) (8092382983819,8092382983833) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4194667/33554432:ℚ) (370421176127,370421176138) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (363/33554432:ℚ) (134685,134688) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33554069/33554432:ℚ) (9999828535446,9999828535449) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw40,pw7,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (7600635/8388608:ℚ) (8552639565672,8552639565684) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1836549/8388608:ℚ) (900368391347,900368391365) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (260603/8388608:ℚ) (40769502546,40769502550) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw40,pw40,![pw241,pw242,pw243,pw241]⟩

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(-2065/4096:ℚ), (167461/262144:ℚ), (-15736981/16777216:ℚ)]

private def mixed_10010100 : ℚ := (285311/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw94,pw93,pw111] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw245 := cornerPower qLo qHi (29798123/33554432:ℚ) (8284718859052,8284718859065) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (5853461/33554432:ℚ) (628150969717,628150969732) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (437995/33554432:ℚ) (10315390851,10315390854) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (31895275/33554432:ℚ) (9227701002120,9227701002128) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw40,pw91,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (30977971/33554432:ℚ) (8810624218764,8810624218774) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2576461/33554432:ℚ) (171080529723,171080529731) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (479309/33554432:ℚ) (11899571239,11899571243) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (33075123/33554432:ℚ) (9774543479077,9774543479081) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw91,pw7,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (491721/524288:ℚ) (9033518816121,9033518816130) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (65335/524288:ℚ) (368571576361,368571576372) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (201/524288:ℚ) (38474725,38474728) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw91,pw91,![pw253,pw254,pw255,pw253]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(-284815/524288:ℚ), (125647/262144:ℚ), (-15818961/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (-53815/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw110,pw109,pw121] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def pw256 := cornerPower qLo qHi (31268693/33554432:ℚ) (8942037576645,8942037576655) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3334315/33554432:ℚ) (257448002440,257448002449) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (188587/33554432:ℚ) (2713044584,2713044587) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (32317269/33554432:ℚ) (9421953552369,9421953552375) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw91,pw107,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (512151/524288:ℚ) (9635581557136,9635581557141) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (28521/524288:ℚ) (99075260164,99075260170) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (12137/524288:ℚ) (25577582956,25577582960) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (495767/524288:ℚ) (9151612264468,9151612264476) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw7,pw107,![pw260,pw261,pw262,pw263]⟩

private def shift_10010101010 : Fin 3 → ℚ := ![(-31819/262144:ℚ), (-99553/524288:ℚ), (-15376607/16777216:ℚ)]

private def mixed_10010101010 : ℚ := (-333119/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt11 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw92,pw108,pw121] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def pw264 := cornerPower qLo qHi (33149189/33554432:ℚ) (9809258478475,9809258478479) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (2502395/33554432:ℚ) (163351355307,163351355314) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (405243/33554432:ℚ) (9119844821,9119844824) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (31052037/33554432:ℚ) (8844035650635,8844035650646) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw91,![pw264,pw265,pw266,pw267]⟩

private def shift_10010101011 : Fin 3 → ℚ := ![(-290321/1048576:ℚ), (152763/524288:ℚ), (-15628923/16777216:ℚ)]

private def mixed_10010101011 : ℚ := (-85037/16384:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw92,pw109,pw58] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw268 := cornerPower qLo qHi (31848869/33554432:ℚ) (9206430614630,9206430614638) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (5899867/33554432:ℚ) (636062294267,636062294282) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (391589/33554432:ℚ) (8637642425,8637642428) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (29751717/33554432:ℚ) (8264278708632,8264278708645) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw91,pw40,![pw268,pw269,pw270,pw271]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(-849137/1048576:ℚ), (895543/1048576:ℚ), (-4052979/4194304:ℚ)]

private def mixed_1001010110 : ℚ := (56423/16384:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt53 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw41,pw109,pw58] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw272 := cornerPower qLo qHi (8099059/8388608:ℚ) (9458469375984,9458469375991) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (813837/8388608:ℚ) (247851372401,247851372410) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (27405/8388608:ℚ) (1148166757,1148166760) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (7836915/8388608:ℚ) (8977856452400,8977856452410) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw107,pw91,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (510079/524288:ℚ) (9573868911947,9573868911952) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (79745/524288:ℚ) (505489731593,505489731606) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (2175/524288:ℚ) (1676655882,1676655885) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (460927/524288:ℚ) (8153437266818,8153437266832) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw107,pw40,![pw276,pw277,pw278,pw279]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(-531709/524288:ℚ), (929661/1048576:ℚ), (-16426197/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (129905/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw110,pw109,pw58] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def pw280 := cornerPower qLo qHi (32789143/33554432:ℚ) (9640930493857,9640930493862) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2862441/33554432:ℚ) (202140777150,202140777159) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (241001/33554432:ℚ) (4001904115,4001904118) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (31216279/33554432:ℚ) (8918292146862,8918292146872) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw120,pw91,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (16538551/16777216:ℚ) (9775470452751,9775470452756) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (2335817/16777216:ℚ) (439366151884,439366151896) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (23479/16777216:ℚ) (299538842,299538845) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (14703543/16777216:ℚ) (8113065405836,8113065405850) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw120,pw40,![pw284,pw285,pw286,pw287]⟩

private def shift_100101011110 : Fin 3 → ℚ := ![(-11453/32768:ℚ), (360739/524288:ℚ), (-2009717/2097152:ℚ)]

private def mixed_100101011110 : ℚ := (-39139/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw54,pw109,pw68] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def box_1001010111110 : RayRectangle := box_100101011111.half true false

private def pw288 := cornerPower qLo qHi (8248667/8388608:ℚ) (9736885427239,9736885427244) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (926373/8388608:ℚ) (304328779856,304328779866) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (8869/8388608:ℚ) (192063316,192063319) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (7593307/8388608:ℚ) (8539573878837,8539573878849) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw120,pw148,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (33421141/33554432:ℚ) (9937112436188,9937112436191) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (3279019/33554432:ℚ) (250713910231,250713910240) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (133291/33554432:ℚ) (1565257397,1565257400) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (30275413/33554432:ℚ) (8496026676827,8496026676840) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw7,pw148,![pw292,pw293,pw294,pw295]⟩

private def shift_1001010111110 : Fin 3 → ℚ := ![(4369/32768:ℚ), (15771/32768:ℚ), (-15828069/16777216:ℚ)]

private def mixed_1001010111110 : ℚ := (-66427/8192:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt59 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw92,pw109,pw68] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half true true

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 true check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 false check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw296 := cornerPower qLo qHi (31722893/33554432:ℚ) (9148780380059,9148780380067) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (10220147/33554432:ℚ) (1519481277438,1519481277460) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (2362765/33554432:ℚ) (149142415198,149142415206) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (27528589/33554432:ℚ) (7307136314187,7307136314206) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw40,pw15,![pw296,pw297,pw298,pw299]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(-1179243/2097152:ℚ), (1184073/2097152:ℚ), (-7790683/8388608:ℚ)]

private def mixed_10010110 : ℚ := (203637/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt53 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw18,pw92,pw58] (by decide +kernel) (gx:=gap8Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw300 := cornerPower qLo qHi (33026269/33554432:ℚ) (9751670305024,9751670305029) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (8916771/33554432:ℚ) (1224015933558,1224015933578) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1568989/33554432:ℚ) (77946001288,77946001294) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (26734813/33554432:ℚ) (6976015001700,6976015001720) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw91,pw15,![pw300,pw301,pw302,pw303]⟩

private def shift_100101110 : Fin 3 → ℚ := ![(-270353/524288:ℚ), (1062705/2097152:ℚ), (-15483535/16777216:ℚ)]

private def mixed_100101110 : ℚ := (142953/131072:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 2 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt67 pt60 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw94,pw93,pw244] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half false false

private theorem check_1001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_omitted (r:=box_1001011110) (main:=2) ![⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8655380965571,8655380965596),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half false true

private theorem check_1001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_omitted (r:=box_1001011111) (main:=2) ![⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 false check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw304 := cornerPower qLo qHi (16158281/16777216:ℚ) (9421626857787,9421626857793) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (9007543/16777216:ℚ) (3731471674781,3731471674809) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (3575369/16777216:ℚ) (862695874796,862695874813) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (11963977/16777216:ℚ) (5851365800924,5851365800948) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw304,pw305,pw306,pw307]⟩

private def shift_100110 : Fin 3 → ℚ := ![(-158565/524288:ℚ), (1658579/4194304:ℚ), (-7445569/8388608:ℚ)]

private def mixed_100110 : ℚ := (519791/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 2 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt48 pt50 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw170,pw169,pw121] (by decide +kernel) (gx:=gap3Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw308 := cornerPower qLo qHi (15387093/16777216:ℚ) (8718937223529,8718937223540) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (7681579/16777216:ℚ) (2899150306435,2899150306462) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (2804181/16777216:ℚ) (586976447958,586976447972) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (13289941/16777216:ℚ) (6912048847242,6912048847262) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw171,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (16575983/16777216:ℚ) (9810560951635,9810560951640) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (6492689/16777216:ℚ) (2220891887719,2220891887744) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1895919/16777216:ℚ) (315644933355,315644933366) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (12381679/16777216:ℚ) (6178449259781,6178449259804) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw40,pw171,![pw312,pw313,pw314,pw315]⟩

private def shift_10011100 : Fin 3 → ℚ := ![(-532829/2097152:ℚ), (376073/1048576:ℚ), (-1839689/2097152:ℚ)]

private def mixed_10011100 : ℚ := (84067/262144:ℚ)

private def form_10011100 : CornerBilinear := cornerBilinearOf 2 shift_10011100 mixed_10011100

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100) (cross:=mixed_10011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100) (ps:=profiles) box_10011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt70 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw180,pw110,pw77] (by decide +kernel) (gx:=gap8Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10011101 : RayRectangle := box_1001110.half true true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw316 := cornerPower qLo qHi (5736431/8388608:ℚ) (5475262044098,5475262044123) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (8943633/8388608:ℚ) (11068788948258,11068788948268) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (7833583/8388608:ℚ) (8971807258682,8971807258692) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw181,![pw316,pw317,pw316,pw318]⟩

private def pw319 := cornerPower qLo qHi (15559037/16777216:ℚ) (8873864512807,8873864512817) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (13801091/16777216:ℚ) (7338121783063,7338121783081) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (7170429/16777216:ℚ) (2599392463438,2599392463464) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (11364733/16777216:ℚ) (5393698904926,5393698904951) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw3,pw181,![pw319,pw320,pw321,pw322]⟩

private def shift_10100 : Fin 3 → ℚ := ![(-752073/4194304:ℚ), (771509/2097152:ℚ), (-7279675/8388608:ℚ)]

private def mixed_10100 : ℚ := (143367/524288:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 2 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt72 pt48 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw190,pw170,pw190] (by decide +kernel) (gx:=gap1Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private def box_101010 : RayRectangle := box_10101.half false false

private def pw323 := cornerPower qLo qHi (6555921/8388608:ℚ) (6765812459744,6765812459765) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (10221295/8388608:ℚ) (13677766255305,13677766255337) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw323,pw324,pw323,pw323]⟩

private def pw325 := cornerPower qLo qHi (13478543/16777216:ℚ) (7068163770240,7068163770259) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (15881585/16777216:ℚ) (9167197755405,9167197755413) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (9284239/16777216:ℚ) (3914772288621,3914772288649) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw181,pw181,![pw325,pw326,pw327,pw325]⟩

private def pw328 := cornerPower qLo qHi (30226097/33554432:ℚ) (8474102382625,8474102382638) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (36882767/33554432:ℚ) (11617164022427,11617164022442) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (21837489/33554432:ℚ) (5062088055434,5062088055460) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw181,pw0,![pw328,pw329,pw330,pw330]⟩

private def shift_101010 : Fin 3 → ℚ := ![(156095/4194304:ℚ), (238035/1048576:ℚ), (-1560933/2097152:ℚ)]

private def mixed_101010 : ℚ := (8949/1048576:ℚ)

private def form_101010 : CornerBilinear := cornerBilinearOf 2 shift_101010 mixed_101010

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010) (cross:=mixed_101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010) (ps:=profiles) box_101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw59,pw42,pw68] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_101011 : RayRectangle := box_10101.half false true

private def box_1010110 : RayRectangle := box_101011.half false false

private def pw331 := cornerPower qLo qHi (29017675/33554432:ℚ) (7943447471567,7943447471582) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (29702581/33554432:ℚ) (8242656411563,8242656411576) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (16434763/33554432:ℚ) (3226139238948,3226139238975) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (24823371/33554432:ℚ) (6202198072355,6202198072378) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw200,pw181,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (16137399/16777216:ℚ) (9402335730384,9402335730390) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (17417033/16777216:ℚ) (10611149230765,10611149230772) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (9845943/16777216:ℚ) (4296754024667,4296754024695) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw200,pw0,![pw335,pw336,pw337,pw337]⟩

private def pw338 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_1010110 : Fin 3 → ℚ := ![(899/2097152:ℚ), (996621/4194304:ℚ), (-12950355/16777216:ℚ)]

private def mixed_1010110 : ℚ := (743/32768:ℚ)

private def form_1010110 : CornerBilinear := cornerBilinearOf 2 shift_1010110 mixed_1010110

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110) (cross:=mixed_1010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110) (ps:=profiles) box_1010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw338,pw17,pw42] (by decide +kernel) (gx:=gap25Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 false check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def box_1011000 : RayRectangle := box_101100.half false false

private def box_10110000 : RayRectangle := box_1011000.half true false

private def pw339 := cornerPower qLo qHi (29503399/33554432:ℚ) (8155220738565,8155220738580) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (25022553/33554432:ℚ) (6281260630632,6281260630654) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (12726183/33554432:ℚ) (2151041557502,2151041557528) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (25309095/33554432:ℚ) (6395646490806,6395646490828) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw3,pw200,![pw339,pw340,pw341,pw342]⟩

private def pw343 := cornerPower qLo qHi (30073131/33554432:ℚ) (8406231768263,8406231768276) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (20258517/33554432:ℚ) (4494359052144,4494359052171) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (9101611/33554432:ℚ) (1264474652552,1264474652573) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (25878827/33554432:ℚ) (6625334698823,6625334698845) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw171,pw3,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (7915861/8388608:ℚ) (9121621253940,9121621253948) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (5715627/8388608:ℚ) (5443823108923,5443823108948) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (2672981/8388608:ℚ) (1632144441953,1632144441976) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (5818709/8388608:ℚ) (5600253509332,5600253509357) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw171,pw200,![pw347,pw348,pw349,pw350]⟩

private def shift_10110000 : Fin 3 → ℚ := ![(-161723/2097152:ℚ), (566137/2097152:ℚ), (-1713911/2097152:ℚ)]

private def mixed_10110000 : ℚ := (9883/131072:ℚ)

private def form_10110000 : CornerBilinear := cornerBilinearOf 2 shift_10110000 mixed_10110000

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000) (cross:=mixed_10110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000) (ps:=profiles) box_10110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw199,pw18,pw66] (by decide +kernel) (gx:=gap27Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10110001 : RayRectangle := box_1011000.half true true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 true check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half false true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 false check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half true true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted (r:=box_10111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def pw351 := cornerPower qLo qHi (8139547/8388608:ℚ) (9533521971204,9533521971210) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (380133/8388608:ℚ) (74165133230,74165133236) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (249061/8388608:ℚ) (37944895571,37944895575) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (8008475/8388608:ℚ) (9291348173348,9291348173356) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw7,pw120,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (4133093/4194304:ℚ) (9769682433927,9769682433931) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (126747/4194304:ℚ) (39020899489,39020899493) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (192283/4194304:ℚ) (75540622933,75540622938) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (3936485/4194304:ℚ) (9043409915288,9043409915297) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw107,pw120,![pw355,pw356,pw357,pw358]⟩

private def gap28Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000 : Fin 3 → ℚ := ![(-25589/131072:ℚ), (-142221/262144:ℚ), (-15376607/16777216:ℚ)]

private def mixed_1100000000000 : ℚ := (15011/1024:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt82 pt23 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw108,pw58] (by decide +kernel) (gx:=gap11Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def box_11000000000010 : RayRectangle := box_1100000000001.half false false

private def pw359 := cornerPower qLo qHi (16410847/16777216:ℚ) (9656104430887,9656104430893) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (628513/16777216:ℚ) (54853022637,54853022641) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (15886559/16777216:ℚ) (9171748760360,9171748760368) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw120,pw120,![pw359,pw360,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (16531653/16777216:ℚ) (9769009011407,9769009011411) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (769851/16777216:ℚ) (75652578650,75652578655) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (507707/16777216:ℚ) (39108645533,39108645537) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (15745221/16777216:ℚ) (9042755421233,9042755421242) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw120,pw107,![pw362,pw363,pw364,pw365]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw147.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010 : Fin 3 → ℚ := ![(10387/131072:ℚ), (10667/65536:ℚ), (-1945187/2097152:ℚ)]

private def mixed_11000000000010 : ℚ := (-2767/512:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt58 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw108,pw58] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half false true

private def pw366 := cornerPower qLo qHi (33326643/33554432:ℚ) (9892616423654,9892616423657) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1276365/33554432:ℚ) (56196576309,56196576314) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (31229491/33554432:ℚ) (8924275461934,8924275461943) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw107,pw107,![pw366,pw367,pw367,pw368]⟩

private def shift_11000000000011 : Fin 3 → ℚ := ![(39381/262144:ℚ), (40819/262144:ℚ), (-15580103/16777216:ℚ)]

private def mixed_11000000000011 : ℚ := (-20287/4096:ℚ)

private def form_11000000000011 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011 mixed_11000000000011

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011) (cross:=mixed_11000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011) (ps:=profiles) box_11000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt85 pt83 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw108,pw58] (by decide +kernel) (gx:=gap29Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 false check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half false false

private def pw369 := cornerPower qLo qHi (32923341/33554432:ℚ) (9703544744988,9703544744993) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1679667/33554432:ℚ) (86838826605,86838826610) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (893235/33554432:ℚ) (31917301058,31917301062) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (31612621/33554432:ℚ) (9098426530660,9098426530669) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw146,pw107,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (33318561/33554432:ℚ) (9888814296541,9888814296545) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (2333023/33554432:ℚ) (146177822011,146177822018) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (498015/33554432:ℚ) (12643992544,12643992548) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (30959265/33554432:ℚ) (8802193260966,8802193260976) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw146,pw91,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap30Cap : ℚ := 4*(pw377.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw377 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000100 : Fin 3 → ℚ := ![(4545/65536:ℚ), (152763/524288:ℚ), (-15628923/16777216:ℚ)]

private def mixed_11000000000100 : ℚ := (-23695/4096:ℚ)

private def form_11000000000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000100 mixed_11000000000100

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000100) (cross:=mixed_11000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000100) (ps:=profiles) box_11000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw93,pw109,pw58] (by decide +kernel) (gx:=gap30Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private def box_110000000001010 : RayRectangle := box_11000000000101.half true false

private def pw378 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (33132121/33554432:ℚ) (9801254618453,9801254618457) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (1995175/33554432:ℚ) (114078095806,114078095813) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (684455/33554432:ℚ) (20930108413,20930108417) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (31297113/33554432:ℚ) (8954922601125,8954922601135) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw146,pw378,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (16641645/16777216:ℚ) (9872227586890,9872227586894) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (922003/16777216:ℚ) (100685507443,100685507449) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (397715/16777216:ℚ) (26558373893,26558373897) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (15593069/16777216:ℚ) (8904647744166,8904647744176) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw120,pw378,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw387.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw387 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw109.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001010 : Fin 3 → ℚ := ![(13515/131072:ℚ), (8071/32768:ℚ), (-121961/131072:ℚ)]

private def mixed_110000000001010 : ℚ := (-2801/512:ℚ)

private def form_110000000001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000001010 mixed_110000000001010

private theorem check_110000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001010) (cross:=mixed_110000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001010) (ps:=profiles) box_110000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt85 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw109,pw58] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_110000000001011 : RayRectangle := box_11000000000101.half true true

private def pw388 := cornerPower qLo qHi (33481427/33554432:ℚ) (9965537627871,9965537627874) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (2170157/33554432:ℚ) (130337533230,130337533236) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (597293/33554432:ℚ) (16865883565,16865883568) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (30859987/33554432:ℚ) (8757497681876,8757497681887) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw120,pw91,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw392.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw392 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001011 : Fin 3 → ℚ := ![(7497/65536:ℚ), (87401/262144:ℚ), (-15679507/16777216:ℚ)]

private def mixed_110000000001011 : ℚ := (-11697/2048:ℚ)

private def form_110000000001011 : CornerBilinear := cornerBilinearOf 2 shift_110000000001011 mixed_110000000001011

private theorem check_110000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001011) (cross:=mixed_110000000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001011) (ps:=profiles) box_110000000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt88 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw93,pw109,pw68] (by decide +kernel) (gx:=gap31Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_split box_11000000000101 true check_110000000001010 check_110000000001011

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def box_11000000000110 : RayRectangle := box_1100000000011.half true false

private def box_110000000001100 : RayRectangle := box_11000000000110.half false false

private def pw393 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (4149713/4194304:ℚ) (9832022245029,9832022245033) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (175663/4194304:ℚ) (65456682836,65456682841) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (142895/4194304:ℚ) (47189033634,47189033639) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (3920337/4194304:ℚ) (8984682664160,8984682664170) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw393,pw107,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (4178583/4194304:ℚ) (9940657936885,9940657936888) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (212329/4194304:ℚ) (88397992102,88397992108) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (114025/4194304:ℚ) (32998020692,32998020697) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (3883671/4194304:ℚ) (8851860462189,8851860462200) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw393,pw378,![pw398,pw399,pw400,pw401]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw147.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001100 : Fin 3 → ℚ := ![(9313/65536:ℚ), (4007/16384:ℚ), (-7810615/8388608:ℚ)]

private def mixed_110000000001100 : ℚ := (-343/64:ℚ)

private def form_110000000001100 : CornerBilinear := cornerBilinearOf 2 shift_110000000001100 mixed_110000000001100

private theorem check_110000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001100) (cross:=mixed_110000000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001100) (ps:=profiles) box_110000000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt90 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw108,pw58] (by decide +kernel) (gx:=gap34Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_110000000001101 : RayRectangle := box_11000000000110.half false true

private def box_1100000000011010 : RayRectangle := box_110000000001101.half true false

private def pw402 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (33315863/33554432:ℚ) (9887545159160,9887545159164) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (1549289/33554432:ℚ) (76400538516,76400538522) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (1025001/33554432:ℚ) (39695495954,39695495959) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (31218711/33554432:ℚ) (8919393414861,8919393414870) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw393,pw402,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (33450199/33554432:ℚ) (9950809707393,9950809707397) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (1414953/33554432:ℚ) (66170448192,66170448198) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (1152809/33554432:ℚ) (47821889705,47821889709) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (31090903/33554432:ℚ) (8861586904906,8861586904916) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw107,pw402,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw411.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw411 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw109.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000011010 : Fin 3 → ℚ := ![(23721/131072:ℚ), (1819/8192:ℚ), (-15625799/16777216:ℚ)]

private def mixed_1100000000011010 : ℚ := (-5397/1024:ℚ)

private def form_1100000000011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000011010 mixed_1100000000011010

private theorem check_1100000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011010) (cross:=mixed_1100000000011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011010) (ps:=profiles) box_1100000000011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt94 pt86 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw108,pw68] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1100000000011011 : RayRectangle := box_110000000001101.half true true

private theorem check_1100000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000011011) (main:=2) ![⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9535302314482,9535302314493),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001101 :=
  adaptiveCornerCheck_split box_110000000001101 true check_1100000000011010 check_1100000000011011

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

private def pw412 := cornerPower qLo qHi (32925475/33554432:ℚ) (9704541637084,9704541637089) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (891101/33554432:ℚ) (31796527973,31796527977) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (1677533/33554432:ℚ) (86664026083,86664026089) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (31614755/33554432:ℚ) (9099400012309,9099400012318) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw107,pw146,![pw412,pw413,pw414,pw415]⟩

private def pw416 := cornerPower qLo qHi (8330777/8388608:ℚ) (9890953338309,9890953338313) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (123367/8388608:ℚ) (12461509307,12461509310) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (582119/8388608:ℚ) (145726528893,145726528900) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (7740953/8388608:ℚ) (8804242359577,8804242359587) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw91,pw146,![pw416,pw417,pw418,pw419]⟩

private def shift_11000000001000 : Fin 3 → ℚ := ![(150583/524288:ℚ), (1249/16384:ℚ), (-7814773/8388608:ℚ)]

private def mixed_11000000001000 : ℚ := (-2991/512:ℚ)

private def form_11000000001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000 mixed_11000000001000

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000) (cross:=mixed_11000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000) (ps:=profiles) box_11000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt96 pt24 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw109,pw93,pw58] (by decide +kernel) (gx:=gap13Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private def box_110000000010010 : RayRectangle := box_11000000001001.half false false

private def pw420 := cornerPower qLo qHi (33135559/33554432:ℚ) (9802866638643,9802866638647) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (681017/33554432:ℚ) (20763724055,20763724059) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (1991737/33554432:ℚ) (113766689685,113766689692) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (31300551/33554432:ℚ) (8956481781557,8956481781566) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw378,pw146,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (2080381/2097152:ℚ) (9873546773627,9873546773631) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (49539/2097152:ℚ) (26410034114,26410034118) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (115075/2097152:ℚ) (100442780538,100442780544) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1949309/2097152:ℚ) (8905917655018,8905917655028) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw378,pw120,![pw424,pw425,pw426,pw427]⟩

private def shift_110000000010010 : Fin 3 → ℚ := ![(1979/8192:ℚ), (14339/131072:ℚ), (-7805679/8388608:ℚ)]

private def mixed_110000000010010 : ℚ := (-2817/512:ℚ)

private def form_110000000010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010 mixed_110000000010010

private theorem check_110000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010) (cross:=mixed_110000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010) (ps:=profiles) box_110000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt83 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw109,pw108,pw58] (by decide +kernel) (gx:=gap32Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_110000000010011 : RayRectangle := box_11000000001001.half false true

private def pw428 := cornerPower qLo qHi (33485455/33554432:ℚ) (9967437920607,9967437920610) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (593265/33554432:ℚ) (16685966704,16685966707) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (2166129/33554432:ℚ) (129954310812,129954310819) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (30864015/33554432:ℚ) (8759309477994,8759309478005) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw91,pw120,![pw428,pw429,pw430,pw431]⟩

private def shift_110000000010011 : Fin 3 → ℚ := ![(86405/262144:ℚ), (15965/131072:ℚ), (-15680589/16777216:ℚ)]

private def mixed_110000000010011 : ℚ := (-5905/1024:ℚ)

private def form_110000000010011 : CornerBilinear := cornerBilinearOf 2 shift_110000000010011 mixed_110000000010011

private theorem check_110000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010011) (cross:=mixed_110000000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010011) (ps:=profiles) box_110000000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw109,pw93,pw68] (by decide +kernel) (gx:=gap33Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_split box_11000000001001 false check_110000000010010 check_110000000010011

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def box_110000000010100 : RayRectangle := box_11000000001010.half true false

private def pw432 := cornerPower qLo qHi (33198427/33554432:ℚ) (9832361631761,9832361631765) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1142437/33554432:ℚ) (47141739094,47141739099) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (1404581/33554432:ℚ) (65403315486,65403315491) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (31363419/33554432:ℚ) (8985010948050,8985010948060) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw107,pw393,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower qLo qHi (2089425/2097152:ℚ) (9941664693440,9941664693443) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (56879/2097152:ℚ) (32875637880,32875637884) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (106031/2097152:ℚ) (88221874180,88221874186) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (1941969/2097152:ℚ) (8852825026331,8852825026341) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw378,pw393,![pw436,pw437,pw438,pw439]⟩

private def shift_110000000010100 : Fin 3 → ℚ := ![(31417/131072:ℚ), (19431/131072:ℚ), (-7810771/8388608:ℚ)]

private def mixed_110000000010100 : ℚ := (-11021/2048:ℚ)

private def form_110000000010100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100 mixed_110000000010100

private theorem check_110000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100) (cross:=mixed_110000000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100) (ps:=profiles) box_110000000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt101 pt99 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw108,pw58] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_110000000010101 : RayRectangle := box_11000000001010.half true true

private def box_1100000000101010 : RayRectangle := box_110000000010101.half false false

private def pw440 := cornerPower qLo qHi (33317301/33554432:ℚ) (9888221585909,9888221585912) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (1023563/33554432:ℚ) (39607265900,39607265905) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (1547851/33554432:ℚ) (76288175360,76288175365) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (31220149/33554432:ℚ) (8920044599400,8920044599410) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw402,pw393,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower qLo qHi (16725461/16777216:ℚ) (9951150601701,9951150601705) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (576043/16777216:ℚ) (47774361984,47774361989) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (707115/16777216:ℚ) (66116866745,66116866751) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (15545813/16777216:ℚ) (8861913521622,8861913521632) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw402,pw107,![pw444,pw445,pw446,pw447]⟩

private def shift_1100000000101010 : Fin 3 → ℚ := ![(28413/131072:ℚ), (6119/32768:ℚ), (-15625927/16777216:ℚ)]

private def mixed_1100000000101010 : ℚ := (-5405/1024:ℚ)

private def form_1100000000101010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101010 mixed_1100000000101010

private theorem check_1100000000101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101010) (cross:=mixed_1100000000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101010) (ps:=profiles) box_1100000000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt86 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw108,pw108,pw68] (by decide +kernel) (gx:=gap36Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1100000000101011 : RayRectangle := box_110000000010101.half false true

private theorem check_1100000000101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101011) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9535302314482,9535302314493),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101 :=
  adaptiveCornerCheck_split box_110000000010101 false check_1100000000101010 check_1100000000101011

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

private def box_1100000001 : RayRectangle := box_110000000.half false true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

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
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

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

private def box_1101 : RayRectangle := box_110.half false true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_omitted (r:=box_1110) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1111 : RayRectangle := box_111.half false true

private def pw448 := cornerPower qLo qHi (23797571/16777216:ℚ) (17402734419741,17402734419809) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (1368253/16777216:ℚ) (188227703344,188227703352) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (7020355/16777216:ℚ) (2513693285738,2513693285765) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw448,pw449,pw449,pw450]⟩

private def pw451 := cornerPower qLo qHi (25780977/16777216:ℚ) (19757021481387,19757021481480) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (7773455/16777216:ℚ) (2954301564254,2954301564281) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (615153/16777216:ℚ) (53016504579,53016504584) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw451,pw452,pw453,pw453]⟩

private def pw454 := cornerPower qLo qHi (51657581/33554432:ℚ) (19815128297692,19815128297786) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1325933/33554432:ℚ) (59694696074,59694696079) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (15451283/33554432:ℚ) (2925552243389,2925552243416) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw454,pw455,pw456,pw455]⟩

private def pw457 := cornerPower qLo qHi (31730095/16777216:ℚ) (27456217857121,27456217857310) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (1824337/16777216:ℚ) (296965932046,296965932056) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw457,pw458,pw458,pw458]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw459 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def pw460 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(6080983/4194304:ℚ), (12257593/8388608:ℚ), (-3828059/2097152:ℚ)]

private def mixed_1111 : ℚ := (-7835797/4194304:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 2 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw459,pw180,pw180,pw460] (by decide +kernel) (gx:=gap37Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)], ![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)], ![(19/120:ℚ), (499/1200:ℚ), (511/1200:ℚ), (0:ℚ)], ![(627/4000:ℚ), (16467/40000:ℚ), (16863/40000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)], ![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)], ![(320331577513/768000000000:ℚ), (320331577513/768000000000:ℚ), (63668422487/384000000000:ℚ)], ![(511/1200:ℚ), (499/1200:ℚ), (19/120:ℚ)], ![(40460121746951/96000000000000:ℚ), (39622177972859/96000000000000:ℚ), (1591770028019/9600000000000:ℚ)], ![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)], ![(2650381079237/6144000000000:ℚ), (2650381079237/6144000000000:ℚ), (421618920763/3072000000000:ℚ)], ![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)], ![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)], ![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitZeroBox010110Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)], ![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)], ![(19/120:ℚ), (499/1200:ℚ), (511/1200:ℚ), (0:ℚ)], ![(627/4000:ℚ), (16467/40000:ℚ), (16863/40000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)], ![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)], ![(320331577513/768000000000:ℚ), (320331577513/768000000000:ℚ), (63668422487/384000000000:ℚ)], ![(511/1200:ℚ), (499/1200:ℚ), (19/120:ℚ)], ![(40460121746951/96000000000000:ℚ), (39622177972859/96000000000000:ℚ), (1591770028019/9600000000000:ℚ)], ![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)], ![(2650381079237/6144000000000:ℚ), (2650381079237/6144000000000:ℚ), (421618920763/3072000000000:ℚ)], ![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)], ![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)], ![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010110Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

