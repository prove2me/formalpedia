-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g1_rational480pack2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:00:12.795275+00:00
-- url     : https://prove2.me/submissions/21cac3c3-aef5-4260-b877-b6e981a4196d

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

namespace HlawkaHighG1RationalPack480Bin2P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def box_11000000001001001011 : RayRectangle := ⟨⟨(17/512:ℚ),(9/256:ℚ)⟩,⟨(7/512:ℚ),(1/64:ℚ)⟩⟩

private def box_110000000010010010110 : RayRectangle := box_11000000001001001011.half true false

private def box_1100000000100100101100 : RayRectangle := box_110000000010010010110.half false false

private def box_11000000001001001011000 : RayRectangle := box_1100000000100100101100.half true false

private def pw0 := cornerPower qLo qHi (17/512:ℚ) (45302702149,45302702154) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (16763321/16777216:ℚ) (9986876417049,9986876417052) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (243271/16777216:ℚ) (12185436803,12185436807) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (570951/16777216:ℚ) (47106753712,47106753717) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15976889/16777216:ℚ) (9254541907330,9254541907338) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (29/2048:ℚ) (11735786114,11735786117) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (2095951/2097152:ℚ) (9990924734601,9990924734604) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30897/2097152:ℚ) (12496909884,12496909887) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (70833/2097152:ℚ) (46547381338,46547381343) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1996623/2097152:ℚ) (9250957051541,9250957051549) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (35/1024:ℚ) (47432651404,47432651408) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (33541393/33554432:ℚ) (9993841654934,9993841654938) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (471791/33554432:ℚ) (11605104854,11605104857) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1159919/33554432:ℚ) (48290206805,48290206809) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (31935761/33554432:ℚ) (9246272725342,9246272725350) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (8387511/8388608:ℚ) (9997927382755,9997927382758) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (119881/8388608:ℚ) (11908032404,11908032407) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (287817/8388608:ℚ) (47720610299,47720610304) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (7982007/8388608:ℚ) (9242724381709,9242724381717) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (512/17:ℚ) (41092842742437,41092842743932) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (35/1024:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((35/1024:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (29/2048:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((29/2048:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw24 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_11000000001001001011000 : Fin 3 → ℚ := ![(3789/16384:ℚ), (559/2048:ℚ), (-4020281/4194304:ℚ)]

private def mixed_11000000001001001011000 : ℚ := (-77/8:ℚ)

private def form_11000000001001001011000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011000 mixed_11000000001001001011000

private theorem check_11000000001001001011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011000) (cross:=mixed_11000000001001001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011000) (ps:=profiles) box_11000000001001001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_11000000001001001011001 : RayRectangle := box_1100000000100100101100.half true true

private def box_110000000010010010110010 : RayRectangle := box_11000000001001001011001.half false false

private def pw28 := cornerPower qLo qHi (15/1024:ℚ) (12383630803,12383630807) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (33543751/33554432:ℚ) (9994955239213,9994955239216) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (502201/33554432:ℚ) (12812851910,12812851913) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (1124793/33554432:ℚ) (45993006519,45993006524) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (31938119/33554432:ℚ) (9247354810899,9247354810907) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw28,![pw29,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (69/2048:ℚ) (46363162415,46363162419) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (33542649/33554432:ℚ) (9994434805237,9994434805240) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (486919/33554432:ℚ) (12200405345,12200405349) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1142279/33554432:ℚ) (47131405965,47131405970) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (31937017/33554432:ℚ) (9246849097582,9246849097590) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw33,pw6,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (16775611/16777216:ℚ) (9998483780839,9998483780842) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (247365/16777216:ℚ) (12512058545,12512058548) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (566853/16777216:ℚ) (46571990271,46571990276) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (15964603/16777216:ℚ) (9243264883174,9243264883182) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw33,pw28,![pw38,pw39,pw40,pw41]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (69/2048:ℚ) pw21.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((69/2048:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (2048/29:ℚ) (58529672586948,58529672589608) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (29/2048:ℚ) (15/1024:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((29/2048:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(29/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110010 : Fin 3 → ℚ := ![(1861/8192:ℚ), (2241/8192:ℚ), (-16079977/16777216:ℚ)]

private def mixed_110000000010010010110010 : ℚ := (-19/2:ℚ)

private def form_110000000010010010110010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110010 mixed_110000000010010010110010

private theorem check_110000000010010010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110010) (cross:=mixed_110000000010010010110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110010) (ps:=profiles) box_110000000010010010110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_110000000010010010110011 : RayRectangle := box_11000000001001001011001.half false true

private def box_1100000000100100101100110 : RayRectangle := box_110000000010010010110011.half true false

private def box_11000000001001001011001100 : RayRectangle := box_1100000000100100101100110.half false false

private def pw43 := cornerPower qLo qHi (59/4096:ℚ) (12058102634,12058102637) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (8386735/8388608:ℚ) (9996461342701,9996461342704) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (122705/8388608:ℚ) (12355689744,12355689748) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (284497/8388608:ℚ) (46851096326,46851096331) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (7983279/8388608:ℚ) (9245058991177,9245058991184) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw33,pw43,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (139/4096:ℚ) (46896781704,46896781709) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (33546351/33554432:ℚ) (9996183163001,9996183163004) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (483217/33554432:ℚ) (12053713793,12053713797) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1146769/33554432:ℚ) (47425375464,47425375469) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (31932527/33554432:ℚ) (9244788719627,9244788719635) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw48,pw6,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (8387663/8388608:ℚ) (9998214554532,9998214554535) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (121777/8388608:ℚ) (12207912021,12207912024) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (285617/8388608:ℚ) (47143766578,47143766583) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (7982159/8388608:ℚ) (9243003348751,9243003348759) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw48,pw43,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (2048/69:ℚ) (40844611966982,40844611968461) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (69/2048:ℚ) (139/4096:ℚ) pw58.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((69/2048:ℚ):ℝ) ((139/4096:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(69/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := cornerBlendUpper qHi (29/2048:ℚ) (59/4096:ℚ) pw42.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((29/2048:ℚ):ℝ) ((59/4096:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(29/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011001100 : Fin 3 → ℚ := ![(487/2048:ℚ), (1185/4096:ℚ), (-16085719/16777216:ℚ)]

private def mixed_11000000001001001011001100 : ℚ := (-10:ℚ)

private def form_11000000001001001011001100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011001100 mixed_11000000001001001011001100

private theorem check_11000000001001001011001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011001100) (cross:=mixed_11000000001001001011001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011001100) (ps:=profiles) box_11000000001001001011001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000000001001001011001101 : RayRectangle := box_1100000000100100101100110.half false true

private def box_110000000010010010110011010 : RayRectangle := box_11000000001001001011001101.half true false

private def pw59 := cornerPower qLo qHi (117/8192:ℚ) (11896541501,11896541505) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (33548503/33554432:ℚ) (9997199548184,9997199548187) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (485161/33554432:ℚ) (12130663037,12130663041) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1144617/33554432:ℚ) (47284395435,47284395439) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (31930583/33554432:ℚ) (9243896706550,9243896706558) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw48,pw59,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (33552201/33554432:ℚ) (9998946195072,9998946195075) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (481463/33554432:ℚ) (11984440521,11984440525) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1149111/33554432:ℚ) (47578978563,47578978568) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31926089/33554432:ℚ) (9241834736195,9241834736203) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw11,pw59,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower (2-qHi) (2-qLo) (4096/139:ℚ) (40722397204360,40722397205832) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (139/4096:ℚ) (35/1024:ℚ) pw68.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((139/4096:ℚ):ℝ) ((35/1024:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(139/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (29/2048:ℚ) (117/8192:ℚ) pw42.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((29/2048:ℚ):ℝ) ((117/8192:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(29/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110011010 : Fin 3 → ℚ := ![(983/4096:ℚ), (591/2048:ℚ), (-4021699/4194304:ℚ)]

private def mixed_110000000010010010110011010 : ℚ := (-10:ℚ)

private def form_110000000010010010110011010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110011010 mixed_110000000010010010110011010

private theorem check_110000000010010010110011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110011010) (cross:=mixed_110000000010010010110011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110011010) (ps:=profiles) box_110000000010010010110011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_110000000010010010110011011 : RayRectangle := box_11000000001001001011001101.half true true

private def box_1100000000100100101100110110 : RayRectangle := box_110000000010010010110011011.half false false

private def pw70 := cornerPower qLo qHi (279/8192:ℚ) (47164435672,47164435677) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33550353/33554432:ℚ) (9998073329873,9998073329876) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (483311/33554432:ℚ) (12057430431,12057430434) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1146863/33554432:ℚ) (47431537044,47431537049) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (31928337/33554432:ℚ) (9242866158979,9242866158986) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw70,pw59,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (33552505/33554432:ℚ) (9999089785981,9999089785984) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (485255/33554432:ℚ) (12134388413,12134388417) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1144711/33554432:ℚ) (47290550249,47290550253) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (31926393/33554432:ℚ) (9241974214372,9241974214380) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw43,![pw75,pw76,pw77,pw78]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (139/4096:ℚ) (279/8192:ℚ) pw68.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((139/4096:ℚ):ℝ) ((279/8192:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(139/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (8192/117:ℚ) (58321527195409,58321527198054) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (117/8192:ℚ) (59/4096:ℚ) pw79.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((117/8192:ℚ):ℝ) ((59/4096:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(117/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101100110110 : Fin 3 → ℚ := ![(549/2048:ℚ), (733/2048:ℚ), (-4025783/4194304:ℚ)]

private def mixed_1100000000100100101100110110 : ℚ := (-12:ℚ)

private def form_1100000000100100101100110110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101100110110 mixed_1100000000100100101100110110

private theorem check_1100000000100100101100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101100110110) (cross:=mixed_1100000000100100101100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101100110110) (ps:=profiles) box_1100000000100100101100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt9 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1100000000100100101100110111 : RayRectangle := box_110000000010010010110011011.half false true

private def box_11000000001001001011001101110 : RayRectangle := box_1100000000100100101100110111.half true false

private def pw80 := cornerPower qLo qHi (235/16384:ℚ) (11977221528,11977221531) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (33551429/33554432:ℚ) (9998581553160,9998581553163) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (484283/33554432:ℚ) (12095886833,12095886837) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1145787/33554432:ℚ) (47361024284,47361024289) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (31927365/33554432:ℚ) (9242420182704,9242420182712) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw80,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (16776639/16777216:ℚ) (9999454907080,9999454907083) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (241217/16777216:ℚ) (12022771428,12022771432) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (574017/16777216:ℚ) (47508319359,47508319364) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (15962559/16777216:ℚ) (9241389237090,9241389237098) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw11,pw80,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower (2-qHi) (2-qLo) (8192/279:ℚ) (40661755363781,40661755365249) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (279/8192:ℚ) (35/1024:ℚ) pw89.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((279/8192:ℚ):ℝ) ((35/1024:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(279/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower qLo qHi (1/32768:ℚ) (696916,696919) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (117/8192:ℚ) (235/16384:ℚ) pw79.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((117/8192:ℚ):ℝ) ((235/16384:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(117/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011001101110 : Fin 3 → ℚ := ![(217/1024:ℚ), (227/1024:ℚ), (-16071047/16777216:ℚ)]

private def mixed_11000000001001001011001101110 : ℚ := (-8:ℚ)

private def form_11000000001001001011001101110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011001101110 mixed_11000000001001001011001101110

private theorem check_11000000001001001011001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011001101110) (cross:=mixed_11000000001001001011001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011001101110) (ps:=profiles) box_11000000001001001011001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000000001001001011001101111 : RayRectangle := box_1100000000100100101100110111.half true true

private def box_110000000010010010110011011110 : RayRectangle := box_11000000001001001011001101111.half false false

private def pw91 := cornerPower qLo qHi (559/16384:ℚ) (47298473370,47298473374) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16776177/16777216:ℚ) (9999018462770,9999018462773) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (241679/16777216:ℚ) (12059288908,12059288912) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (573455/16777216:ℚ) (47434617945,47434617949) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (15963121/16777216:ℚ) (9241904933996,9241904934004) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw91,pw80,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (16776715/16777216:ℚ) (9999526703787,9999526703790) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (242165/16777216:ℚ) (12097747496,12097747500) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (572917/16777216:ℚ) (47364103494,47364103498) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (15962635/16777216:ℚ) (9241458974840,9241458974848) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw91,pw43,![pw96,pw97,pw98,pw99]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (279/8192:ℚ) (559/16384:ℚ) pw89.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((279/8192:ℚ):ℝ) ((559/16384:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(279/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (16384/235:ℚ) (58218396067499,58218396070136) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (235/16384:ℚ) (59/4096:ℚ) pw100.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((235/16384:ℚ):ℝ) ((59/4096:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(235/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110011011110 : Fin 3 → ℚ := ![(99/1024:ℚ), (-13/256:ℚ), (-16005203/16777216:ℚ)]

private def mixed_110000000010010010110011011110 : ℚ := (0:ℚ)

private def form_110000000010010010110011011110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110011011110 mixed_110000000010010010110011011110

private theorem check_110000000010010010110011011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110011011110) (cross:=mixed_110000000010010010110011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110011011110) (ps:=profiles) box_110000000010010010110011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110000000010010010110011011111 : RayRectangle := box_11000000001001001011001101111.half false true

private def pw101 := cornerPower qLo qHi (33554355/33554432:ℚ) (9999963628639,9999963628642) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (483405/33554432:ℚ) (12061147491,12061147495) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1146957/33554432:ℚ) (47437698919,47437698924) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (31924147/33554432:ℚ) (9240943745910,9240943745918) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw11,pw43,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (16384/559:ℚ) (40631549654306,40631549655772) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (559/16384:ℚ) (35/1024:ℚ) pw105.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((559/16384:ℚ):ℝ) ((35/1024:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(559/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110011011111 : Fin 3 → ℚ := ![(335/1024:ℚ), (507/1024:ℚ), (-16137127/16777216:ℚ)]

private def mixed_110000000010010010110011011111 : ℚ := (-16:ℚ)

private def form_110000000010010010110011011111 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110011011111 mixed_110000000010010010110011011111

private theorem check_110000000010010010110011011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110011011111) (cross:=mixed_110000000010010010110011011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110011011111) (ps:=profiles) box_110000000010010010110011011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_11000000001001001011001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001101111 :=
  adaptiveCornerCheck_split box_11000000001001001011001101111 false check_110000000010010010110011011110 check_110000000010010010110011011111

private theorem check_1100000000100100101100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100110111 :=
  adaptiveCornerCheck_split box_1100000000100100101100110111 true check_11000000001001001011001101110 check_11000000001001001011001101111

private theorem check_110000000010010010110011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011011 :=
  adaptiveCornerCheck_split box_110000000010010010110011011 false check_1100000000100100101100110110 check_1100000000100100101100110111

private theorem check_11000000001001001011001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001101 :=
  adaptiveCornerCheck_split box_11000000001001001011001101 true check_110000000010010010110011010 check_110000000010010010110011011

private theorem check_1100000000100100101100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100110 :=
  adaptiveCornerCheck_split box_1100000000100100101100110 false check_11000000001001001011001100 check_11000000001001001011001101

private def box_1100000000100100101100111 : RayRectangle := box_110000000010010010110011.half true true

private def box_11000000001001001011001110 : RayRectangle := box_1100000000100100101100111.half false false

private def box_110000000010010010110011100 : RayRectangle := box_11000000001001001011001110.half true false

private def pw106 := cornerPower qLo qHi (119/8192:ℚ) (12220466670,12220466674) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33549083/33554432:ℚ) (9997473487518,9997473487521) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (492773/33554432:ℚ) (12433703437,12433703441) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1135845/33554432:ℚ) (46711335999,46711336004) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (31931163/33554432:ℚ) (9244162838814,9244162838822) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw33,pw106,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (33552799/33554432:ℚ) (9999228654228,9999228654231) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (489057/33554432:ℚ) (12285421465,12285421468) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1140321/33554432:ℚ) (47003423037,47003423042) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (31926687/33554432:ℚ) (9242109105190,9242109105198) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw48,pw106,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower (2-qHi) (2-qLo) (4096/59:ℚ) (58115884074372,58115884077003) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (59/4096:ℚ) (119/8192:ℚ) pw115.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((59/4096:ℚ):ℝ) ((119/8192:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(59/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110011100 : Fin 3 → ℚ := ![(107/512:ℚ), (457/2048:ℚ), (-8034865/8388608:ℚ)]

private def mixed_110000000010010010110011100 : ℚ := (-8:ℚ)

private def form_110000000010010010110011100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110011100 mixed_110000000010010010110011100

private theorem check_110000000010010010110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110011100) (cross:=mixed_110000000010010010110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110011100) (ps:=profiles) box_110000000010010010110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt19 pt9 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110000000010010010110011101 : RayRectangle := box_11000000001001001011001110.half true true

private def box_1100000000100100101100111010 : RayRectangle := box_110000000010010010110011101.half false false

private def pw116 := cornerPower qLo qHi (277/8192:ℚ) (46629690338,46629690343) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16775471/16777216:ℚ) (9998351528986,9998351528989) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (245457/16777216:ℚ) (12359440475,12359440479) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (569041/16777216:ℚ) (46857230264,46857230269) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (15964463/16777216:ℚ) (9243136409783,9243136409791) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw116,pw106,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (8388271/8388608:ℚ) (9999363272085,9999363272088) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (123217/8388608:ℚ) (12437502887,12437502891) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (283985/8388608:ℚ) (46717528363,46717528368) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (7981743/8388608:ℚ) (9242239867391,9242239867399) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw116,pw28,![pw121,pw122,pw123,pw124]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (69/2048:ℚ) (277/8192:ℚ) pw58.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((69/2048:ℚ):ℝ) ((277/8192:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(69/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (8192/119:ℚ) (57912692315950,57912692318566) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (119/8192:ℚ) (15/1024:ℚ) pw125.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((119/8192:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(119/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101100111010 : Fin 3 → ℚ := ![(273/1024:ℚ), (737/2048:ℚ), (-8051387/8388608:ℚ)]

private def mixed_1100000000100100101100111010 : ℚ := (-12:ℚ)

private def form_1100000000100100101100111010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101100111010 mixed_1100000000100100101100111010

private theorem check_1100000000100100101100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101100111010) (cross:=mixed_1100000000100100101100111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101100111010) (ps:=profiles) box_1100000000100100101100111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt6 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100000000100100101100111011 : RayRectangle := box_110000000010010010110011101.half false true

private def box_11000000001001001011001110110 : RayRectangle := box_1100000000100100101100111011.half true false

private def pw126 := cornerPower qLo qHi (239/16384:ℚ) (12301948899,12301948902) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33552013/33554432:ℚ) (9998857395813,9998857395816) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (491891/33554432:ℚ) (12398449007,12398449010) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1137011/33554432:ℚ) (46787360070,46787360074) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (31927949/33554432:ℚ) (9242688134575,9242688134583) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw116,pw126,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (2097117/2097152:ℚ) (9999735482135,9999735482138) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (30627/2097152:ℚ) (12324263974,12324263978) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (71203/2097152:ℚ) (46933341838,46933341843) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1995357/2097152:ℚ) (9241661765982,9241661765990) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw48,pw126,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (8192/277:ℚ) (40783348503778,40783348505254) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (277/8192:ℚ) (139/4096:ℚ) pw135.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((277/8192:ℚ):ℝ) ((139/4096:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(277/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (119/8192:ℚ) (239/16384:ℚ) pw125.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((119/8192:ℚ):ℝ) ((239/16384:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(119/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011001110110 : Fin 3 → ℚ := ![(667/2048:ℚ), (507/1024:ℚ), (-16136291/16777216:ℚ)]

private def mixed_11000000001001001011001110110 : ℚ := (-16:ℚ)

private def form_11000000001001001011001110110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011001110110 mixed_11000000001001001011001110110

private theorem check_11000000001001001011001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011001110110) (cross:=mixed_11000000001001001011001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011001110110) (ps:=profiles) box_11000000001001001011001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11000000001001001011001110111 : RayRectangle := box_1100000000100100101100111011.half true true

private def box_110000000010010010110011101110 : RayRectangle := box_11000000001001001011001110111.half false false

private def pw136 := cornerPower qLo qHi (555/16384:ℚ) (46763165643,46763165648) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (33552943/33554432:ℚ) (9999296671588,9999296671591) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (490961/33554432:ℚ) (12361315998,12361316002) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1138129/33554432:ℚ) (46860297345,46860297349) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (31926831/33554432:ℚ) (9242175174428,9242175174436) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw136,pw126,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (16777007/16777216:ℚ) (9999802556063,9999802556066) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (245969/16777216:ℚ) (12400326712,12400326716) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (568529/16777216:ℚ) (46790425461,46790425466) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15962927/16777216:ℚ) (9241726916426,9241726916434) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw136,pw28,![pw141,pw142,pw143,pw144]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (277/8192:ℚ) (555/16384:ℚ) pw135.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((277/8192:ℚ):ℝ) ((555/16384:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(277/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (16384/239:ℚ) (57812000187594,57812000190203) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (239/16384:ℚ) (15/1024:ℚ) pw145.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((239/16384:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(239/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110011101110 : Fin 3 → ℚ := ![(47/512:ℚ), (-47/1024:ℚ), (-2000451/2097152:ℚ)]

private def mixed_110000000010010010110011101110 : ℚ := (0:ℚ)

private def form_110000000010010010110011101110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110011101110 mixed_110000000010010010110011101110

private theorem check_110000000010010010110011101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110011101110) (cross:=mixed_110000000010010010110011101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110011101110) (ps:=profiles) box_110000000010010010110011101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_110000000010010010110011101111 : RayRectangle := box_11000000001001001011001110111.half false true

private def box_1100000000100100101100111011110 : RayRectangle := box_110000000010010010110011101111.half true false

private def box_11000000001001001011001110111100 : RayRectangle := box_1100000000100100101100111011110.half false false

private def pw146 := cornerPower qLo qHi (479/32768:ℚ) (12342764913,12342764917) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33553479/33554432:ℚ) (9999549848819,9999549848822) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (491449/33554432:ℚ) (12380795720,12380795724) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1137593/33554432:ℚ) (46825323973,46825323978) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (31926343/33554432:ℚ) (9241951273829,9241951273837) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw136,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (1111/32768:ℚ) (46829956086,46829956091) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (33553407/33554432:ℚ) (9999515839799,9999515839802) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (490497/33554432:ℚ) (12342804797,12342804800) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1138689/33554432:ℚ) (46896846981,46896846986) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (31926271/33554432:ℚ) (9241918239484,9241918239492) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw151,pw126,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (33553943/33554432:ℚ) (9999769019078,9999769019081) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (490985/33554432:ℚ) (12362273753,12362273756) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1138153/33554432:ℚ) (46861863542,46861863547) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (31925783/33554432:ℚ) (9241694341183,9241694341191) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw151,pw146,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (1/65536:ℚ) (232304,232307) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (16384/555:ℚ) (40752834003435,40752834004909) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (555/16384:ℚ) (1111/32768:ℚ) pw161.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((555/16384:ℚ):ℝ) ((1111/32768:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(555/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (239/16384:ℚ) (479/32768:ℚ) pw145.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((239/16384:ℚ):ℝ) ((479/32768:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(239/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011001110111100 : Fin 3 → ℚ := ![(3/32:ℚ), (-3/64:ℚ), (-16004479/16777216:ℚ)]

private def mixed_11000000001001001011001110111100 : ℚ := (0:ℚ)

private def form_11000000001001001011001110111100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011001110111100 mixed_11000000001001001011001110111100

private theorem check_11000000001001001011001110111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011001110111100) (cross:=mixed_11000000001001001011001110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011001110111100) (ps:=profiles) box_11000000001001001011001110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_11000000001001001011001110111101 : RayRectangle := box_1100000000100100101100111011110.half false true

private theorem check_11000000001001001011001110111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001110111101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011001110111101) (main:=2) ![⟨(46863364499,46863364504),
    (1381209721941,1381209721994),
    (1381936819189,1381936819242)⟩,⟨(12322350669,12322350672),
    (843326907032,843326907073),
    (844358498371,844358498412)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241918698294,9241918698302),
    (9713051189639,9713051189647),
    (9713415669549,9713415669557)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101100111011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111011110 :=
  adaptiveCornerCheck_split box_1100000000100100101100111011110 false check_11000000001001001011001110111100 check_11000000001001001011001110111101

private def box_1100000000100100101100111011111 : RayRectangle := box_110000000010010010110011101111.half true true

private theorem check_1100000000100100101100111011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111011111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101100111011111) (main:=2) ![⟨(46829956086,46829956091),
    (1380482353020,1380482353073),
    (1381936819189,1381936819242)⟩,⟨(12363191626,12363191630),
    (844358498371,844358498412),
    (845389196257,845389196298)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241683788649,9241683788656),
    (9712868946045,9712868946053),
    (9713415669549,9713415669557)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110011101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011101111 :=
  adaptiveCornerCheck_split box_110000000010010010110011101111 true check_1100000000100100101100111011110 check_1100000000100100101100111011111

private theorem check_11000000001001001011001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001110111 :=
  adaptiveCornerCheck_split box_11000000001001001011001110111 false check_110000000010010010110011101110 check_110000000010010010110011101111

private theorem check_1100000000100100101100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111011 :=
  adaptiveCornerCheck_split box_1100000000100100101100111011 true check_11000000001001001011001110110 check_11000000001001001011001110111

private theorem check_110000000010010010110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011101 :=
  adaptiveCornerCheck_split box_110000000010010010110011101 false check_1100000000100100101100111010 check_1100000000100100101100111011

private theorem check_11000000001001001011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001110 :=
  adaptiveCornerCheck_split box_11000000001001001011001110 true check_110000000010010010110011100 check_110000000010010010110011101

private def box_11000000001001001011001111 : RayRectangle := box_1100000000100100101100111.half false true

private def box_110000000010010010110011110 : RayRectangle := box_11000000001001001011001111.half true false

private def box_1100000000100100101100111100 : RayRectangle := box_110000000010010010110011110.half false false

private def box_11000000001001001011001111000 : RayRectangle := box_1100000000100100101100111100.half true false

private def pw162 := cornerPower qLo qHi (237/16384:ℚ) (12139184465,12139184469) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16775863/16777216:ℚ) (9998721835802,9998721835805) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (244041/16777216:ℚ) (12246624227,12246624230) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (570697/16777216:ℚ) (47073542821,47073542826) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15963831/16777216:ℚ) (9242556452390,9242556452398) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw48,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (8388395/8388608:ℚ) (9999597555987,9999597555990) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (121557/8388608:ℚ) (12172974813,12172974816) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (285909/8388608:ℚ) (47220180395,47220180400) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (7981355/8388608:ℚ) (9241527795180,9241527795188) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw70,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (59/4096:ℚ) (237/16384:ℚ) pw115.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((59/4096:ℚ):ℝ) ((237/16384:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(59/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011001111000 : Fin 3 → ℚ := ![(431/2048:ℚ), (57/256:ℚ), (-8035223/8388608:ℚ)]

private def mixed_11000000001001001011001111000 : ℚ := (-8:ℚ)

private def form_11000000001001001011001111000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011001111000 mixed_11000000001001001011001111000

private theorem check_11000000001001001011001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011001111000) (cross:=mixed_11000000001001001011001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011001111000) (ps:=profiles) box_11000000001001001011001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt30 pt13 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap8Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11000000001001001011001111001 : RayRectangle := box_1100000000100100101100111100.half true true

private def box_110000000010010010110011110010 : RayRectangle := box_11000000001001001011001111001.half false false

private def pw171 := cornerPower qLo qHi (557/16384:ℚ) (47030538416,47030538420) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (33552653/33554432:ℚ) (9999159692356,9999159692359) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (487155/33554432:ℚ) (12209779025,12209779028) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1142515/33554432:ℚ) (47146840567,47146840572) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (31926541/33554432:ℚ) (9242042118503,9242042118511) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw171,pw162,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (33553727/33554432:ℚ) (9999666991323,9999666991326) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (488129/33554432:ℚ) (12248493414,12248493417) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1141441/33554432:ℚ) (47076615119,47076615124) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (31925567/33554432:ℚ) (9241595239295,9241595239303) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw171,pw106,![pw176,pw177,pw178,pw179]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (139/4096:ℚ) (557/16384:ℚ) pw68.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((139/4096:ℚ):ℝ) ((557/16384:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(139/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw180 := cornerPower (2-qHi) (2-qLo) (16384/237:ℚ) (58013984899211,58013984901834) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (237/16384:ℚ) (119/8192:ℚ) pw180.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((237/16384:ℚ):ℝ) ((119/8192:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(237/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110011110010 : Fin 3 → ℚ := ![(167/512:ℚ), (507/1024:ℚ), (-16136569/16777216:ℚ)]

private def mixed_110000000010010010110011110010 : ℚ := (-16:ℚ)

private def form_110000000010010010110011110010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110011110010 mixed_110000000010010010110011110010

private theorem check_110000000010010010110011110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110011110010) (cross:=mixed_110000000010010010110011110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110011110010) (ps:=profiles) box_110000000010010010110011110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt20 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_110000000010010010110011110011 : RayRectangle := box_11000000001001001011001111001.half false true

private def box_1100000000100100101100111100110 : RayRectangle := box_110000000010010010110011110011.half true false

private def pw181 := cornerPower qLo qHi (475/32768:ℚ) (12179800543,12179800547) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (16776595/16777216:ℚ) (9999413340652,9999413340655) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (243821/16777216:ℚ) (12229130565,12229130569) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (570989/16777216:ℚ) (47111723014,47111723019) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (15963027/16777216:ℚ) (9241818677902,9241818677910) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw171,pw181,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (33554117/33554432:ℚ) (9999851208382,9999851208385) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (486715/33554432:ℚ) (12192304815,12192304818) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1143099/33554432:ℚ) (47185042685,47185042690) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (31924933/33554432:ℚ) (9241304359168,9241304359176) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw70,pw181,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower (2-qHi) (2-qLo) (16384/557:ℚ) (40692037769478,40692037770948) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (557/16384:ℚ) (279/8192:ℚ) pw190.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((557/16384:ℚ):ℝ) ((279/8192:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw190 (B:=(557/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (237/16384:ℚ) (475/32768:ℚ) pw180.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((237/16384:ℚ):ℝ) ((475/32768:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(237/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101100111100110 : Fin 3 → ℚ := ![(97/1024:ℚ), (-25/512:ℚ), (-1000285/1048576:ℚ)]

private def mixed_1100000000100100101100111100110 : ℚ := (0:ℚ)

private def form_1100000000100100101100111100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101100111100110 mixed_1100000000100100101100111100110

private theorem check_1100000000100100101100111100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101100111100110) (cross:=mixed_1100000000100100101100111100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101100111100110) (ps:=profiles) box_1100000000100100101100111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt31 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1100000000100100101100111100111 : RayRectangle := box_110000000010010010110011110011.half true true

private theorem check_1100000000100100101100111100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111100111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101100111100111) (main:=2) ![⟨(47097469482,47097469487),
    (1383390200047,1383390200100),
    (1384842498350,1384842498403)⟩,⟨(12200127353,12200127357),
    (840226745768,840226745809),
    (841261033397,841261033438)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241683788649,9241683788656),
    (9712868946045,9712868946053),
    (9713415669549,9713415669557)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110011110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011110011 :=
  adaptiveCornerCheck_split box_110000000010010010110011110011 true check_1100000000100100101100111100110 check_1100000000100100101100111100111

private theorem check_11000000001001001011001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001111001 :=
  adaptiveCornerCheck_split box_11000000001001001011001111001 false check_110000000010010010110011110010 check_110000000010010010110011110011

private theorem check_1100000000100100101100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111100 :=
  adaptiveCornerCheck_split box_1100000000100100101100111100 true check_11000000001001001011001111000 check_11000000001001001011001111001

private def box_1100000000100100101100111101 : RayRectangle := box_110000000010010010110011110.half false true

private def box_11000000001001001011001111010 : RayRectangle := box_1100000000100100101100111101.half true false

private def box_110000000010010010110011110100 : RayRectangle := box_11000000001001001011001111010.half false false

private def box_1100000000100100101100111101000 : RayRectangle := box_110000000010010010110011110100.half true false

private def pw191 := cornerPower qLo qHi (473/32768:ℚ) (12098618481,12098618484) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (16776521/16777216:ℚ) (9999343433622,9999343433625) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (242871/16777216:ℚ) (12153695790,12153695793) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (572087/16777216:ℚ) (47255393218,47255393222) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (15962953/16777216:ℚ) (9241750774378,9241750774386) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw70,pw191,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (2097123/2097152:ℚ) (9999780827871,9999780827874) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (30301/2097152:ℚ) (12116993733,12116993737) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (71581/2097152:ℚ) (47328860789,47328860793) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1995299/2097152:ℚ) (9241235998241,9241235998249) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw91,pw191,![pw196,pw197,pw198,pw199]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (59/4096:ℚ) (473/32768:ℚ) pw115.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((59/4096:ℚ):ℝ) ((473/32768:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(59/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101100111101000 : Fin 3 → ℚ := ![(571/1024:ℚ), (533/512:ℚ), (-16269051/16777216:ℚ)]

private def mixed_1100000000100100101100111101000 : ℚ := (-32:ℚ)

private def form_1100000000100100101100111101000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101100111101000 mixed_1100000000100100101100111101000

private theorem check_1100000000100100101100111101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101100111101000) (cross:=mixed_1100000000100100101100111101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101100111101000) (ps:=profiles) box_1100000000100100101100111101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt36 pt17 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap12Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1100000000100100101100111101001 : RayRectangle := box_110000000010010010110011110100.half true true

private theorem check_1100000000100100101100111101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111101001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101100111101001) (main:=2) ![⟨(47231436972,47231436977),
    (1384842498350,1384842498403),
    (1386293716842,1386293716895)⟩,⟨(12118895209,12118895212),
    (838155455456,838155455497),
    (839191554022,839191554062)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241683788649,9241683788656),
    (9712868946045,9712868946053),
    (9713415669549,9713415669557)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110011110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011110100 :=
  adaptiveCornerCheck_split box_110000000010010010110011110100 true check_1100000000100100101100111101000 check_1100000000100100101100111101001

private def box_110000000010010010110011110101 : RayRectangle := box_11000000001001001011001111010.half false true

private theorem check_110000000010010010110011110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011110101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110011110101) (main:=2) ![⟨(47365544851,47365544856),
    (1386293716842,1386293716895),
    (1387743858255,1387743858308)⟩,⟨(12098618481,12098618484),
    (837118447359,837118447400),
    (839191554022,839191554062)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9712504451578,9712504451586),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001111010 :=
  adaptiveCornerCheck_split box_11000000001001001011001111010 false check_110000000010010010110011110100 check_110000000010010010110011110101

private def box_11000000001001001011001111011 : RayRectangle := box_1100000000100100101100111101.half true true

private theorem check_11000000001001001011001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001111011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011001111011) (main:=2) ![⟨(47298473370,47298473374),
    (1384842498350,1384842498403),
    (1387743858255,1387743858308)⟩,⟨(12179800543,12179800547),
    (839191554022,839191554062),
    (841261033397,841261033438)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240509273476,9240509273484),
    (9712139947406,9712139947414),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111101 :=
  adaptiveCornerCheck_split box_1100000000100100101100111101 true check_11000000001001001011001111010 check_11000000001001001011001111011

private theorem check_110000000010010010110011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011110 :=
  adaptiveCornerCheck_split box_110000000010010010110011110 false check_1100000000100100101100111100 check_1100000000100100101100111101

private def box_110000000010010010110011111 : RayRectangle := box_11000000001001001011001111.half true true

private def box_1100000000100100101100111110 : RayRectangle := box_110000000010010010110011111.half false false

private def box_11000000001001001011001111100 : RayRectangle := box_1100000000100100101100111110.half true false

private def box_110000000010010010110011111000 : RayRectangle := box_11000000001001001011001111100.half false false

private def box_1100000000100100101100111110000 : RayRectangle := box_110000000010010010110011111000.half true false

private def pw200 := cornerPower qLo qHi (477/32768:ℚ) (12261182803,12261182807) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4194167/4194304:ℚ) (9999482303169,9999482303172) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (61193/4194304:ℚ) (12304817144,12304817147) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (142473/4194304:ℚ) (46968344957,46968344961) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3990775/4194304:ℚ) (9241885663992,9241885664000) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw48,pw200,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (4194283/4194304:ℚ) (9999920644368,9999920644371) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (61077/4194304:ℚ) (12267867566,12267867569) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (142613/4194304:ℚ) (47041516885,47041516889) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (3990635/4194304:ℚ) (9241371802682,9241371802690) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw171,pw200,![pw205,pw206,pw207,pw208]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (119/8192:ℚ) (477/32768:ℚ) pw125.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((119/8192:ℚ):ℝ) ((477/32768:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(119/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101100111110000 : Fin 3 → ℚ := ![(3/32:ℚ), (-25/512:ℚ), (-16004003/16777216:ℚ)]

private def mixed_1100000000100100101100111110000 : ℚ := (0:ℚ)

private def form_1100000000100100101100111110000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101100111110000 mixed_1100000000100100101100111110000

private theorem check_1100000000100100101100111110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101100111110000) (cross:=mixed_1100000000100100101100111110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101100111110000) (ps:=profiles) box_1100000000100100101100111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt38 pt33 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap25Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1100000000100100101100111110001 : RayRectangle := box_110000000010010010110011111000.half true true

private theorem check_1100000000100100101100111110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111110001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101100111110001) (main:=2) ![⟨(46963642485,46963642490),
    (1381936819189,1381936819242),
    (1383390200047,1383390200100)⟩,⟨(12281559608,12281559612),
    (842294419594,842294419635),
    (843326907032,843326907073)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241683788649,9241683788656),
    (9712868946045,9712868946053),
    (9713415669549,9713415669557)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110011111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011111000 :=
  adaptiveCornerCheck_split box_110000000010010010110011111000 true check_1100000000100100101100111110000 check_1100000000100100101100111110001

private def box_110000000010010010110011111001 : RayRectangle := box_11000000001001001011001111100.half false true

private theorem check_110000000010010010110011111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011111001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110011111001) (main:=2) ![⟨(47097469482,47097469487),
    (1383390200047,1383390200100),
    (1384842498350,1384842498403)⟩,⟨(12261182803,12261182807),
    (841261033397,841261033438),
    (843326907032,843326907073)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9712504451578,9712504451586),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011001111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001111100 :=
  adaptiveCornerCheck_split box_11000000001001001011001111100 false check_110000000010010010110011111000 check_110000000010010010110011111001

private def box_11000000001001001011001111101 : RayRectangle := box_1100000000100100101100111110.half true true

private theorem check_11000000001001001011001111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001111101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011001111101) (main:=2) ![⟨(47030538416,47030538420),
    (1381936819189,1381936819242),
    (1384842498350,1384842498403)⟩,⟨(12342764913,12342764917),
    (843326907032,843326907073),
    (845389196257,845389196298)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240509273476,9240509273484),
    (9712139947406,9712139947414),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101100111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111110 :=
  adaptiveCornerCheck_split box_1100000000100100101100111110 true check_11000000001001001011001111100 check_11000000001001001011001111101

private def box_1100000000100100101100111111 : RayRectangle := box_110000000010010010110011111.half false true

private theorem check_1100000000100100101100111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100101100111111) (main:=2) ![(1175/262144:ℚ), (601/524288:ℚ), (1:ℚ)] ![(2501/524288:ℚ), (327/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010010110011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011111 :=
  adaptiveCornerCheck_split box_110000000010010010110011111 false check_1100000000100100101100111110 check_1100000000100100101100111111

private theorem check_11000000001001001011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001111 :=
  adaptiveCornerCheck_split box_11000000001001001011001111 true check_110000000010010010110011110 check_110000000010010010110011111

private theorem check_1100000000100100101100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100111 :=
  adaptiveCornerCheck_split box_1100000000100100101100111 false check_11000000001001001011001110 check_11000000001001001011001111

private theorem check_110000000010010010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110011 :=
  adaptiveCornerCheck_split box_110000000010010010110011 true check_1100000000100100101100110 check_1100000000100100101100111

private theorem check_11000000001001001011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011001 :=
  adaptiveCornerCheck_split box_11000000001001001011001 false check_110000000010010010110010 check_110000000010010010110011

private theorem check_1100000000100100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101100 :=
  adaptiveCornerCheck_split box_1100000000100100101100 true check_11000000001001001011000 check_11000000001001001011001

private def box_1100000000100100101101 : RayRectangle := box_110000000010010010110.half false true

private def box_11000000001001001011010 : RayRectangle := box_1100000000100100101101.half true false

private def box_110000000010010010110100 : RayRectangle := box_11000000001001001011010.half false false

private def box_1100000000100100101101000 : RayRectangle := box_110000000010010010110100.half true false

private def pw209 := cornerPower qLo qHi (57/4096:ℚ) (11416704111,11416704115) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8386431/8388608:ℚ) (9995887039362,9995887039365) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (118913/8388608:ℚ) (11755993067,11755993071) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (288897/8388608:ℚ) (48004734629,48004734634) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (7982975/8388608:ℚ) (9244501014408,9244501014416) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw11,pw209,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (71/2048:ℚ) (48511115356,48511115361) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (4193589/4194304:ℚ) (9997298260487,9997298260490) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (58059/4194304:ℚ) (11321057425,11321057428) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (146123/4194304:ℚ) (48889733757,48889733762) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (3990837/4194304:ℚ) (9242113234513,9242113234521) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw214,pw1,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (16776531/16777216:ℚ) (9999352880508,9999352880511) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (234157/16777216:ℚ) (11469839991,11469839994) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (582317/16777216:ℚ) (48601699478,48601699483) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (15961427/16777216:ℚ) (9240350534636,9240350534644) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw214,pw209,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower (2-qHi) (2-qLo) (1024/35:ℚ) (40601420310122,40601420311586) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (35/1024:ℚ) (71/2048:ℚ) pw223.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((35/1024:ℚ):ℝ) ((71/2048:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(35/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (57/4096:ℚ) pw23.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((57/4096:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101101000 : Fin 3 → ℚ := ![(1937/8192:ℚ), (1095/4096:ℚ), (-16083791/16777216:ℚ)]

private def mixed_1100000000100100101101000 : ℚ := (-19/2:ℚ)

private def form_1100000000100100101101000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101101000 mixed_1100000000100100101101000

private theorem check_1100000000100100101101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101101000) (cross:=mixed_1100000000100100101101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101101000) (ps:=profiles) box_1100000000100100101101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1100000000100100101101001 : RayRectangle := box_110000000010010010110100.half true true

private def box_11000000001001001011010010 : RayRectangle := box_1100000000100100101101001.half false false

private def pw224 := cornerPower qLo qHi (141/4096:ℚ) (47970764827,47970764832) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (33549397/33554432:ℚ) (9997621793762,9997621793765) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (471979/33554432:ℚ) (11612435240,11612435244) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1160107/33554432:ℚ) (48302612720,48302612725) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (31927381/33554432:ℚ) (9242427523813,9242427523821) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw224,pw209,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (524277/524288:ℚ) (9999667463673,9999667463676) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7435/524288:ℚ) (11763358479,11763358483) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (18059/524288:ℚ) (48017113429,48017113434) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (498805/524288:ℚ) (9240656084860,9240656084868) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw224,pw6,![pw229,pw230,pw231,pw232]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (35/1024:ℚ) (141/4096:ℚ) pw223.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((35/1024:ℚ):ℝ) ((141/4096:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(35/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw233 := cornerPower (2-qHi) (2-qLo) (4096/57:ℚ) (58953681411089,58953681413779) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (57/4096:ℚ) (29/2048:ℚ) pw233.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((57/4096:ℚ):ℝ) ((29/2048:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(57/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011010010 : Fin 3 → ℚ := ![(525/2048:ℚ), (329/1024:ℚ), (-4023957/4194304:ℚ)]

private def mixed_11000000001001001011010010 : ℚ := (-11:ℚ)

private def form_11000000001001001011010010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011010010 mixed_11000000001001001011010010

private theorem check_11000000001001001011010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011010010) (cross:=mixed_11000000001001001011010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011010010) (ps:=profiles) box_11000000001001001011010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt3 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_11000000001001001011010011 : RayRectangle := box_1100000000100100101101001.half false true

private def box_110000000010010010110100110 : RayRectangle := box_11000000001001001011010011.half true false

private def box_1100000000100100101101001100 : RayRectangle := box_110000000010010010110100110.half false false

private def pw234 := cornerPower qLo qHi (115/8192:ℚ) (11575839347,11575839350) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (8387891/8388608:ℚ) (9998645317907,9998645317910) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (118477/8388608:ℚ) (11687748318,11687748321) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (289485/8388608:ℚ) (48159686114,48159686119) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (7981363/8388608:ℚ) (9241542476876,9241542476884) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw224,pw234,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (283/8192:ℚ) (48240660864,48240660869) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33551231/33554432:ℚ) (9998488031802,9998488031805) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (470145/33554432:ℚ) (11540997975,11540997978) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1162369/33554432:ℚ) (48451971825,48451971830) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (31925119/33554432:ℚ) (9241389695890,9241389695898) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw239,pw209,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (4194175/4194304:ℚ) (9999512533369,9999512533372) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (59009/4194304:ℚ) (11616062074,11616062077) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (145025/4194304:ℚ) (48308750124,48308750129) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (3990399/4194304:ℚ) (9240505603203,9240505603211) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw239,pw234,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower (2-qHi) (2-qLo) (4096/141:ℚ) (40481660037898,40481660039355) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (141/4096:ℚ) (283/8192:ℚ) pw248.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((141/4096:ℚ):ℝ) ((283/8192:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw248 (B:=(141/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (57/4096:ℚ) (115/8192:ℚ) pw233.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((57/4096:ℚ):ℝ) ((115/8192:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(57/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101101001100 : Fin 3 → ℚ := ![(221/1024:ℚ), (445/2048:ℚ), (-16072251/16777216:ℚ)]

private def mixed_1100000000100100101101001100 : ℚ := (-8:ℚ)

private def form_1100000000100100101101001100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101101001100 mixed_1100000000100100101101001100

private theorem check_1100000000100100101101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101101001100) (cross:=mixed_1100000000100100101101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101101001100) (ps:=profiles) box_1100000000100100101101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1100000000100100101101001101 : RayRectangle := box_110000000010010010110100110.half false true

private def box_11000000001001001011010011010 : RayRectangle := box_1100000000100100101101001101.half true false

private def pw249 := cornerPower qLo qHi (229/16384:ℚ) (11496170104,11496170108) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (33552315/33554432:ℚ) (9999000041574,9999000041577) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (471109/33554432:ℚ) (11578527050,11578527054) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (1161285/33554432:ℚ) (48380374430,48380374435) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (31924155/33554432:ℚ) (9240947416248,9240947416256) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw239,pw249,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (8388537/8388608:ℚ) (9999865851330,9999865851333) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (117319/8388608:ℚ) (11507205857,11507205861) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (290887/8388608:ℚ) (48529888254,48529888258) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (7980473/8388608:ℚ) (9239909190897,9239909190905) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw214,pw249,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (8192/283:ℚ) (40422229635996,40422229637450) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (283/8192:ℚ) (71/2048:ℚ) pw258.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((283/8192:ℚ):ℝ) ((71/2048:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(283/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (57/4096:ℚ) (229/16384:ℚ) pw233.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((57/4096:ℚ):ℝ) ((229/16384:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(57/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011010011010 : Fin 3 → ℚ := ![(673/2048:ℚ), (253/512:ℚ), (-8068869/8388608:ℚ)]

private def mixed_11000000001001001011010011010 : ℚ := (-16:ℚ)

private def form_11000000001001001011010011010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011010011010 mixed_11000000001001001011010011010

private theorem check_11000000001001001011010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011010011010) (cross:=mixed_11000000001001001011010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011010011010) (ps:=profiles) box_11000000001001001011010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_11000000001001001011010011011 : RayRectangle := box_1100000000100100101101001101.half true true

private def box_110000000010010010110100110110 : RayRectangle := box_11000000001001001011010011011.half false false

private def pw259 := cornerPower qLo qHi (567/16384:ℚ) (48375818355,48375818359) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2097077/2097152:ℚ) (9999433179166,9999433179169) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (29387/2097152:ℚ) (11542826669,11542826672) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (72651/2097152:ℚ) (48455077024,48455077029) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1995189/2097152:ℚ) (9240428527582,9240428527590) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw259,pw249,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (8388579/8388608:ℚ) (9999945206800,9999945206803) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (117789/8388608:ℚ) (11580357937,11580357940) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (290333/8388608:ℚ) (48383477935,48383477940) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (7980515/8388608:ℚ) (9239986264919,9239986264926) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw259,pw234,![pw264,pw265,pw266,pw267]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (283/8192:ℚ) (567/16384:ℚ) pw258.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((283/8192:ℚ):ℝ) ((567/16384:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(283/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw268 := cornerPower (2-qHi) (2-qLo) (16384/229:ℚ) (58846697517705,58846697520387) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (229/16384:ℚ) (115/8192:ℚ) pw268.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((229/16384:ℚ):ℝ) ((115/8192:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(229/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110100110110 : Fin 3 → ℚ := ![(-61/512:ℚ), (-627/1024:ℚ), (-7938999/8388608:ℚ)]

private def mixed_110000000010010010110100110110 : ℚ := (16:ℚ)

private def form_110000000010010010110100110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110100110110 mixed_110000000010010010110100110110

private theorem check_110000000010010010110100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110100110110) (cross:=mixed_110000000010010010110100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110100110110) (ps:=profiles) box_110000000010010010110100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_110000000010010010110100110111 : RayRectangle := box_11000000001001001011010011011.half false true

private theorem check_110000000010010010110100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100110111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110100110111) (main:=2) ![⟨(48443449423,48443449428),
    (1397864917010,1397864917063),
    (1399306538762,1399306538815)⟩,⟨(11535979342,11535979346),
    (822503279512,822503279553),
    (824602399468,824602399509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240039482834,9240039482842),
    (9712139947406,9712139947414),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010011011 :=
  adaptiveCornerCheck_split box_11000000001001001011010011011 false check_110000000010010010110100110110 check_110000000010010010110100110111

private theorem check_1100000000100100101101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001101 :=
  adaptiveCornerCheck_split box_1100000000100100101101001101 true check_11000000001001001011010011010 check_11000000001001001011010011011

private theorem check_110000000010010010110100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100110 :=
  adaptiveCornerCheck_split box_110000000010010010110100110 false check_1100000000100100101101001100 check_1100000000100100101101001101

private def box_110000000010010010110100111 : RayRectangle := box_11000000001001001011010011.half true true

private def box_1100000000100100101101001110 : RayRectangle := box_110000000010010010110100111.half false false

private def box_11000000001001001011010011100 : RayRectangle := box_1100000000100100101101001110.half true false

private def box_110000000010010010110100111000 : RayRectangle := box_11000000001001001011010011100.half false false

private def pw269 := cornerPower qLo qHi (231/16384:ℚ) (11655711471,11655711475) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (16776323/16777216:ℚ) (9999156385969,9999156385972) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (237437/16777216:ℚ) (11725530905,11725530909) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (578429/16777216:ℚ) (48088380271,48088380276) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (15962243/16777216:ℚ) (9241099276946,9241099276954) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw224,pw269,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (565/16384:ℚ) (48105642988,48105642992) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (16776241/16777216:ℚ) (9999078922168,9999078922171) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (236495/16777216:ℚ) (11651884849,11651884853) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (579535/16777216:ℚ) (48234196867,48234196871) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (15962161/16777216:ℚ) (9241024034672,9241024034680) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw274,pw234,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (33553565/33554432:ℚ) (9999590470759,9999590470762) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (473955/33554432:ℚ) (11689585559,11689585563) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (1157987/33554432:ℚ) (48162784386,48162784391) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (31923357/33554432:ℚ) (9240581302704,9240581302712) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw274,pw269,![pw279,pw280,pw281,pw282]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (141/4096:ℚ) (565/16384:ℚ) pw248.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((141/4096:ℚ):ℝ) ((565/16384:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw248 (B:=(141/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw283 := cornerPower (2-qHi) (2-qLo) (8192/115:ℚ) (58740372664829,58740372667504) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (115/8192:ℚ) (231/16384:ℚ) pw283.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((115/8192:ℚ):ℝ) ((231/16384:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw283 (B:=(115/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110100111000 : Fin 3 → ℚ := ![(21/64:ℚ), (253/512:ℚ), (-1008591/1048576:ℚ)]

private def mixed_110000000010010010110100111000 : ℚ := (-16:ℚ)

private def form_110000000010010010110100111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110100111000 mixed_110000000010010010110100111000

private theorem check_110000000010010010110100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110100111000) (cross:=mixed_110000000010010010110100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110100111000) (ps:=profiles) box_110000000010010010110100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_110000000010010010110100111001 : RayRectangle := box_11000000001001001011010011100.half false true

private def box_1100000000100100101101001110010 : RayRectangle := box_110000000010010010110100111001.half true false

private def pw284 := cornerPower qLo qHi (461/32768:ℚ) (11615750072,11615750075) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (33553023/33554432:ℚ) (9999334459084,9999334459087) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (473473/33554432:ℚ) (11670749120,11670749123) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1158529/33554432:ℚ) (48198518715,48198518720) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (31923839/33554432:ℚ) (9240802438315,9240802438323) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw274,pw284,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (33553941/33554432:ℚ) (9999768074375,9999768074378) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (472555/33554432:ℚ) (11634904930,11634904933) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1159659/33554432:ℚ) (48273051625,48273051630) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (31922709/33554432:ℚ) (9240284011433,9240284011441) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw239,pw284,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower (2-qHi) (2-qLo) (16384/565:ℚ) (40451907626205,40451907627660) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (565/16384:ℚ) (283/8192:ℚ) pw293.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((565/16384:ℚ):ℝ) ((283/8192:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw293 (B:=(565/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (115/8192:ℚ) (461/32768:ℚ) pw283.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((115/8192:ℚ):ℝ) ((461/32768:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw283 (B:=(115/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101101001110010 : Fin 3 → ℚ := ![(53/512:ℚ), (-29/512:ℚ), (-2000967/2097152:ℚ)]

private def mixed_1100000000100100101101001110010 : ℚ := (0:ℚ)

private def form_1100000000100100101101001110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101101001110010 mixed_1100000000100100101101001110010

private theorem check_1100000000100100101101001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101101001110010) (cross:=mixed_1100000000100100101101001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101101001110010) (ps:=profiles) box_1100000000100100101101001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt47 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1100000000100100101101001110011 : RayRectangle := box_110000000010010010110100111001.half true true

private theorem check_1100000000100100101101001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101101001110011) (main:=2) ![⟨(48173134468,48173134473),
    (1394978503954,1394978504007),
    (1396422239621,1396422239674)⟩,⟨(11635724440,11635724443),
    (825650538811,825650538852),
    (826697734940,826697734981)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240744172103,9240744172111),
    (9712504451578,9712504451586),
    (9713051189639,9713051189647)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100111001 :=
  adaptiveCornerCheck_split box_110000000010010010110100111001 true check_1100000000100100101101001110010 check_1100000000100100101101001110011

private theorem check_11000000001001001011010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010011100 :=
  adaptiveCornerCheck_split box_11000000001001001011010011100 false check_110000000010010010110100111000 check_110000000010010010110100111001

private def box_11000000001001001011010011101 : RayRectangle := box_1100000000100100101101001110.half true true

private def box_110000000010010010110100111010 : RayRectangle := box_11000000001001001011010011101.half false false

private def box_1100000000100100101101001110100 : RayRectangle := box_110000000010010010110100111010.half true false

private def pw294 := cornerPower qLo qHi (463/32768:ℚ) (11695723501,11695723504) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (33553187/33554432:ℚ) (9999411923616,9999411923619) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (475357/33554432:ℚ) (11744439071,11744439075) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1156317/33554432:ℚ) (48052741974,48052741979) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (31924003/33554432:ℚ) (9240877679922,9240877679930) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw224,pw294,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (16777053/16777216:ℚ) (9999846012499,9999846012502) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (237219/16777216:ℚ) (11708472323,11708472326) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (578723/16777216:ℚ) (48127125744,48127125749) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (15961437/16777216:ℚ) (9240359710265,9240359710272) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw274,pw294,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower (2-qHi) (2-qLo) (16384/231:ℚ) (58634699953628,58634699956295) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (231/16384:ℚ) (463/32768:ℚ) pw303.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((231/16384:ℚ):ℝ) ((463/32768:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(231/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101101001110100 : Fin 3 → ℚ := ![(105/1024:ℚ), (-29/512:ℚ), (-4001793/4194304:ℚ)]

private def mixed_1100000000100100101101001110100 : ℚ := (0:ℚ)

private def form_1100000000100100101101001110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101101001110100 mixed_1100000000100100101101001110100

private theorem check_1100000000100100101101001110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101101001110100) (cross:=mixed_1100000000100100101101001110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101101001110100) (ps:=profiles) box_1100000000100100101101001110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt57 pt54 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap41Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_1100000000100100101101001110101 : RayRectangle := box_110000000010010010110100111010.half true true

private theorem check_1100000000100100101101001110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001110101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101101001110101) (main:=2) ![⟨(48038186436,48038186441),
    (1393533707358,1393533707411),
    (1394978503954,1394978504007)⟩,⟨(11715748487,11715748490),
    (827743990743,827743990783),
    (828789309091,828789309132)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240744172103,9240744172111),
    (9712504451578,9712504451586),
    (9713051189639,9713051189647)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100111010 :=
  adaptiveCornerCheck_split box_110000000010010010110100111010 true check_1100000000100100101101001110100 check_1100000000100100101101001110101

private def box_110000000010010010110100111011 : RayRectangle := box_11000000001001001011010011101.half false true

private theorem check_110000000010010010110100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100111011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110100111011) (main:=2) ![⟨(48173134468,48173134473),
    (1394978503954,1394978504007),
    (1396422239621,1396422239674)⟩,⟨(11695723501,11695723504),
    (826697734940,826697734981),
    (828789309091,828789309132)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240039482834,9240039482842),
    (9712139947406,9712139947414),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010011101 :=
  adaptiveCornerCheck_split box_11000000001001001011010011101 false check_110000000010010010110100111010 check_110000000010010010110100111011

private theorem check_1100000000100100101101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001110 :=
  adaptiveCornerCheck_split box_1100000000100100101101001110 true check_11000000001001001011010011100 check_11000000001001001011010011101

private def box_1100000000100100101101001111 : RayRectangle := box_110000000010010010110100111.half false true

private theorem check_1100000000100100101101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101101001111) (main:=2) ![⟨(48375818355,48375818359),
    (1396422239621,1396422239674),
    (1399306538762,1399306538815)⟩,⟨(11655711471,11655711475),
    (824602399468,824602399509),
    (828789309091,828789309132)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9239099927995,9239099928003),
    (9711410909941,9711410909949),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100111 :=
  adaptiveCornerCheck_split box_110000000010010010110100111 false check_1100000000100100101101001110 check_1100000000100100101101001111

private theorem check_11000000001001001011010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010011 :=
  adaptiveCornerCheck_split box_11000000001001001011010011 true check_110000000010010010110100110 check_110000000010010010110100111

private theorem check_1100000000100100101101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101001 :=
  adaptiveCornerCheck_split box_1100000000100100101101001 false check_11000000001001001011010010 check_11000000001001001011010011

private theorem check_110000000010010010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110100 :=
  adaptiveCornerCheck_split box_110000000010010010110100 true check_1100000000100100101101000 check_1100000000100100101101001

private def box_110000000010010010110101 : RayRectangle := box_11000000001001001011010.half false true

private def box_1100000000100100101101010 : RayRectangle := box_110000000010010010110101.half true false

private def box_11000000001001001011010100 : RayRectangle := box_1100000000100100101101010.half false false

private def box_110000000010010010110101000 : RayRectangle := box_11000000001001001011010100.half true false

private def box_1100000000100100101101010000 : RayRectangle := box_110000000010010010110101000.half false false

private def pw304 := cornerPower qLo qHi (113/8192:ℚ) (11258383354,11258383358) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (4193861/4194304:ℚ) (9998326023345,9998326023348) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (58299/4194304:ℚ) (11395320364,11395320368) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (145851/4194304:ℚ) (48745571884,48745571889) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (3990597/4194304:ℚ) (9241232327861,9241232327869) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw214,pw304,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (285/8192:ℚ) (48782127485,48782127490) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (33550535/33554432:ℚ) (9998159292622,9998159292625) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (462649/33554432:ℚ) (11250712299,11250712303) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (1171257/33554432:ℚ) (49040489680,49040489684) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (31924423/33554432:ℚ) (9241070372875,9241070372883) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw309,pw1,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (16776357/16777216:ℚ) (9999188505171,9999188505174) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (232283/16777216:ℚ) (11324689041,11324689045) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (584539/16777216:ℚ) (48895964878,48895964883) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (15961253/16777216:ℚ) (9240190879246,9240190879254) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw309,pw304,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower (2-qHi) (2-qLo) (2048/71:ℚ) (40363095653347,40363095654796) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (71/2048:ℚ) (285/8192:ℚ) pw318.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((71/2048:ℚ):ℝ) ((285/8192:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw318 (B:=(71/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (113/8192:ℚ) pw23.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((113/8192:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101101010000 : Fin 3 → ℚ := ![(561/2048:ℚ), (181/512:ℚ), (-4026369/4194304:ℚ)]

private def mixed_1100000000100100101101010000 : ℚ := (-12:ℚ)

private def form_1100000000100100101101010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101101010000 mixed_1100000000100100101101010000

private theorem check_1100000000100100101101010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101101010000) (cross:=mixed_1100000000100100101101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101101010000) (ps:=profiles) box_1100000000100100101101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1100000000100100101101010001 : RayRectangle := box_110000000010010010110101000.half false true

private def box_11000000001001001011010100010 : RayRectangle := box_1100000000100100101101010001.half true false

private def pw319 := cornerPower qLo qHi (225/16384:ℚ) (11179529336,11179529340) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (33551625/33554432:ℚ) (9998674130175,9998674130178) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (463607/33554432:ℚ) (11287659009,11287659012) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1170167/33554432:ℚ) (48968174437,48968174442) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (31923465/33554432:ℚ) (9240630851592,9240630851600) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw309,pw319,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (143/4096:ℚ) (49053696439,49053696443) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (8388089/8388608:ℚ) (9999019407447,9999019407450) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (115207/8388608:ℚ) (11180606039,11180606042) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (293383/8388608:ℚ) (49191549714,49191549719) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (7980537/8388608:ℚ) (9240026637120,9240026637128) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw324,pw1,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (33553447/33554432:ℚ) (9999534733694,9999534733697) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (461785/33554432:ℚ) (11217429198,11217429202) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1172441/33554432:ℚ) (49119085900,49119085905) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (31921191/33554432:ℚ) (9239587592926,9239587592934) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw324,pw319,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower (2-qHi) (2-qLo) (8192/285:ℚ) (40304255575562,40304255577008) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (285/8192:ℚ) (143/4096:ℚ) pw333.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((285/8192:ℚ):ℝ) ((143/4096:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw333 (B:=(285/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (225/16384:ℚ) pw23.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((225/16384:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011010100010 : Fin 3 → ℚ := ![(451/2048:ℚ), (219/1024:ℚ), (-8037007/8388608:ℚ)]

private def mixed_11000000001001001011010100010 : ℚ := (-8:ℚ)

private def form_11000000001001001011010100010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011010100010 mixed_11000000001001001011010100010

private theorem check_11000000001001001011010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011010100010) (cross:=mixed_11000000001001001011010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011010100010) (ps:=profiles) box_11000000001001001011010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_11000000001001001011010100011 : RayRectangle := box_1100000000100100101101010001.half true true

private def box_110000000010010010110101000110 : RayRectangle := box_11000000001001001011010100011.half false false

private def pw334 := cornerPower qLo qHi (571/16384:ℚ) (48917842409,48917842414) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (4194067/4194304:ℚ) (9999104428517,9999104428520) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (57837/4194304:ℚ) (11252523882,11252523886) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (146413/4194304:ℚ) (49043608746,49043608750) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (3990291/4194304:ℚ) (9240109216825,9240109216833) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw334,pw319,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (16776813/16777216:ℚ) (9999619284032,9999619284035) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (231827/16777216:ℚ) (11289472784,11289472788) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (585107/16777216:ℚ) (48971291805,48971291810) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (15960685/16777216:ℚ) (9239669712415,9239669712423) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw334,pw304,![pw339,pw340,pw341,pw342]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (285/8192:ℚ) (571/16384:ℚ) pw333.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((285/8192:ℚ):ℝ) ((571/16384:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw333 (B:=(285/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw343 := cornerPower (2-qHi) (2-qLo) (16384/225:ℚ) (59278657889611,59278657892324) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (225/16384:ℚ) (113/8192:ℚ) pw343.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((225/16384:ℚ):ℝ) ((113/8192:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw343 (B:=(225/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110101000110 : Fin 3 → ℚ := ![(169/512:ℚ), (505/1024:ℚ), (-4034591/4194304:ℚ)]

private def mixed_110000000010010010110101000110 : ℚ := (-16:ℚ)

private def form_110000000010010010110101000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110101000110 mixed_110000000010010010110101000110

private theorem check_110000000010010010110101000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110101000110) (cross:=mixed_110000000010010010110101000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110101000110) (ps:=profiles) box_110000000010010010110101000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt61 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_110000000010010010110101000111 : RayRectangle := box_11000000001001001011010100011.half false true

private theorem check_110000000010010010110101000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101000111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110101000111) (main:=2) ![⟨(48985752042,48985752047),
    (1403625096425,1403625096479),
    (1405062521805,1405062521858)⟩,⟨(11218930776,11218930780),
    (814068482980,814068483020),
    (816182977434,816182977475)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240039482834,9240039482842),
    (9712139947406,9712139947414),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010100011 :=
  adaptiveCornerCheck_split box_11000000001001001011010100011 false check_110000000010010010110101000110 check_110000000010010010110101000111

private theorem check_1100000000100100101101010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101010001 :=
  adaptiveCornerCheck_split box_1100000000100100101101010001 true check_11000000001001001011010100010 check_11000000001001001011010100011

private theorem check_110000000010010010110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101000 :=
  adaptiveCornerCheck_split box_110000000010010010110101000 false check_1100000000100100101101010000 check_1100000000100100101101010001

private def box_110000000010010010110101001 : RayRectangle := box_11000000001001001011010100.half true true

private def box_1100000000100100101101010010 : RayRectangle := box_110000000010010010110101001.half false false

private def box_11000000001001001011010100100 : RayRectangle := box_1100000000100100101101010010.half true false

private def pw344 := cornerPower qLo qHi (227/16384:ℚ) (11337441737,11337441741) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (33551975/33554432:ℚ) (9998839447061,9998839447064) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (467353/33554432:ℚ) (11432557769,11432557772) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1165721/33554432:ℚ) (48673616062,48673616067) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (31923815/33554432:ℚ) (9240791427367,9240791427375) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw214,pw344,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (16776901/16777216:ℚ) (9999702417583,9999702417586) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (232763/16777216:ℚ) (11361802499,11361802503) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (583995/16777216:ℚ) (48823860908,48823860913) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (15960773/16777216:ℚ) (9239750455862,9239750455870) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw309,pw344,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower (2-qHi) (2-qLo) (8192/113:ℚ) (59169654435005,59169654437710) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (113/8192:ℚ) (227/16384:ℚ) pw353.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((113/8192:ℚ):ℝ) ((227/16384:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw353 (B:=(113/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011010100100 : Fin 3 → ℚ := ![(7/32:ℚ), (221/1024:ℚ), (-8036805/8388608:ℚ)]

private def mixed_11000000001001001011010100100 : ℚ := (-8:ℚ)

private def form_11000000001001001011010100100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011010100100 mixed_11000000001001001011010100100

private theorem check_11000000001001001011010100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011010100100) (cross:=mixed_11000000001001001011010100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011010100100) (ps:=profiles) box_11000000001001001011010100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt67 pt61 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap46Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_11000000001001001011010100101 : RayRectangle := box_1100000000100100101101010010.half true true

private def box_110000000010010010110101001010 : RayRectangle := box_11000000001001001011010100101.half false false

private def pw354 := cornerPower qLo qHi (569/16384:ℚ) (48646551767,48646551772) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (33552889/33554432:ℚ) (9999271165058,9999271165061) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (466439/33554432:ℚ) (11397140505,11397140509) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (1166855/33554432:ℚ) (48748684014,48748684019) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (31922681/33554432:ℚ) (9240271165594,9240271165602) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw354,pw344,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (4194247/4194304:ℚ) (9999784606685,9999784606688) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (58425/4194304:ℚ) (11434380103,11434380106) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (145721/4194304:ℚ) (48676726496,48676726500) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3990215/4194304:ℚ) (9239830282025,9239830282033) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw354,pw209,![pw359,pw360,pw361,pw362]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (71/2048:ℚ) (569/16384:ℚ) pw318.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((71/2048:ℚ):ℝ) ((569/16384:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw318 (B:=(71/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw363 := cornerPower (2-qHi) (2-qLo) (16384/227:ℚ) (59061331347468,59061331350165) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (227/16384:ℚ) (57/4096:ℚ) pw363.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((227/16384:ℚ):ℝ) ((57/4096:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw363 (B:=(227/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110101001010 : Fin 3 → ℚ := ![(55/512:ℚ), (-63/1024:ℚ), (-8004429/8388608:ℚ)]

private def mixed_110000000010010010110101001010 : ℚ := (0:ℚ)

private def form_110000000010010010110101001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110101001010 mixed_110000000010010010110101001010

private theorem check_110000000010010010110101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110101001010) (cross:=mixed_110000000010010010110101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110101001010) (ps:=profiles) box_110000000010010010110101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt42 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_110000000010010010110101001011 : RayRectangle := box_11000000001001001011010100101.half false true

private theorem check_110000000010010010110101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101001011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110101001011) (main:=2) ![⟨(48714322219,48714322224),
    (1400747107505,1400747107558),
    (1402186625857,1402186625911)⟩,⟨(11377047449,11377047452),
    (818293592276,818293592316),
    (820400351667,820400351707)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240039482834,9240039482842),
    (9712139947406,9712139947414),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011010100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010100101 :=
  adaptiveCornerCheck_split box_11000000001001001011010100101 false check_110000000010010010110101001010 check_110000000010010010110101001011

private theorem check_1100000000100100101101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101010010 :=
  adaptiveCornerCheck_split box_1100000000100100101101010010 true check_11000000001001001011010100100 check_11000000001001001011010100101

private def box_1100000000100100101101010011 : RayRectangle := box_110000000010010010110101001.half false true

private theorem check_1100000000100100101101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101010011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101101010011) (main:=2) ![⟨(48917842409,48917842414),
    (1402186625857,1402186625911),
    (1405062521805,1405062521858)⟩,⟨(11337441737,11337441741),
    (816182977434,816182977475),
    (820400351667,820400351707)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9239099927995,9239099928003),
    (9711410909941,9711410909949),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101001 :=
  adaptiveCornerCheck_split box_110000000010010010110101001 false check_1100000000100100101101010010 check_1100000000100100101101010011

private theorem check_11000000001001001011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010100 :=
  adaptiveCornerCheck_split box_11000000001001001011010100 true check_110000000010010010110101000 check_110000000010010010110101001

private def box_11000000001001001011010101 : RayRectangle := box_1100000000100100101101010.half false true

private def box_110000000010010010110101010 : RayRectangle := box_11000000001001001011010101.half true false

private def box_1100000000100100101101010100 : RayRectangle := box_110000000010010010110101010.half false false

private def box_11000000001001001011010101000 : RayRectangle := box_1100000000100100101101010100.half true false

private def box_110000000010010010110101010000 : RayRectangle := box_11000000001001001011010101000.half false false

private def pw364 := cornerPower qLo qHi (573/16384:ℚ) (49189689471,49189689476) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (16776633/16777216:ℚ) (9999449238927,9999449238930) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (229959/16777216:ℚ) (11145632797,11145632800) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (587335/16777216:ℚ) (49267177252,49267177257) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (15960505/16777216:ℚ) (9239504556176,9239504556184) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw364,pw1,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (16777179/16777216:ℚ) (9999965045704,9999965045707) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (230437/16777216:ℚ) (11182374991,11182374994) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (586789/16777216:ℚ) (49194605883,49194605888) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (15960027/16777216:ℚ) (9239065979896,9239065979904) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw364,pw319,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower (2-qHi) (2-qLo) (4096/143:ℚ) (40245706918308,40245706919750) (by decide +kernel)

private def gap55Cap : ℚ := cornerBlendUpper qHi (143/4096:ℚ) (573/16384:ℚ) pw373.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((143/4096:ℚ):ℝ) ((573/16384:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw373 (B:=(143/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110101010000 : Fin 3 → ℚ := ![(169/512:ℚ), (505/1024:ℚ), (-4034591/4194304:ℚ)]

private def mixed_110000000010010010110101010000 : ℚ := (-16:ℚ)

private def form_110000000010010010110101010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110101010000 mixed_110000000010010010110101010000

private theorem check_110000000010010010110101010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110101010000) (cross:=mixed_110000000010010010110101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110101010000) (ps:=profiles) box_110000000010010010110101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap55Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_110000000010010010110101010001 : RayRectangle := box_11000000001001001011010101000.half false true

private theorem check_110000000010010010110101010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101010001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110101010001) (main:=2) ![⟨(49257738083,49257738088),
    (1406498904580,1406498904634),
    (1407934247326,1407934247379)⟩,⟨(11140179082,11140179085),
    (811950084490,811950084530),
    (814068482980,814068483020)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9239099927995,9239099928003),
    (9711775433527,9711775433535),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010101000 :=
  adaptiveCornerCheck_split box_11000000001001001011010101000 false check_110000000010010010110101010000 check_110000000010010010110101010001

private def box_11000000001001001011010101001 : RayRectangle := box_1100000000100100101101010100.half true true

private theorem check_11000000001001001011010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010101001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011010101001) (main:=2) ![⟨(49189689471,49189689476),
    (1405062521805,1405062521858),
    (1407934247326,1407934247379)⟩,⟨(11218930776,11218930780),
    (814068482980,814068483020),
    (816182977434,816182977475)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238630163799,9238630163806),
    (9711410909941,9711410909949),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101010100 :=
  adaptiveCornerCheck_split box_1100000000100100101101010100 true check_11000000001001001011010101000 check_11000000001001001011010101001

private def box_1100000000100100101101010101 : RayRectangle := box_110000000010010010110101010.half false true

private theorem check_1100000000100100101101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101010101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100101101010101) (main:=2) ![(4917/1048576:ℚ), (1091/1048576:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (1189/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010010110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101010 :=
  adaptiveCornerCheck_split box_110000000010010010110101010 false check_1100000000100100101101010100 check_1100000000100100101101010101

private def box_110000000010010010110101011 : RayRectangle := box_11000000001001001011010101.half true true

private theorem check_110000000010010010110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010010110101011) (main:=2) ![(2445/524288:ℚ), (553/524288:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (603/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010101 :=
  adaptiveCornerCheck_split box_11000000001001001011010101 true check_110000000010010010110101010 check_110000000010010010110101011

private theorem check_1100000000100100101101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101010 :=
  adaptiveCornerCheck_split box_1100000000100100101101010 false check_11000000001001001011010100 check_11000000001001001011010101

private def box_1100000000100100101101011 : RayRectangle := box_110000000010010010110101.half true true

private theorem check_1100000000100100101101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101101011) (main:=2) ![⟨(49053696439,49053696443),
    (1399306538762,1399306538815),
    (1410801822968,1410801823021)⟩,⟨(11575839347,11575839350),
    (820400351667,820400351707),
    (828789309091,828789309132)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9708494371681,9708494371689),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110101 :=
  adaptiveCornerCheck_split box_110000000010010010110101 true check_1100000000100100101101010 check_1100000000100100101101011

private theorem check_11000000001001001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011010 :=
  adaptiveCornerCheck_split box_11000000001001001011010 false check_110000000010010010110100 check_110000000010010010110101

private def box_11000000001001001011011 : RayRectangle := box_1100000000100100101101.half true true

private def box_110000000010010010110110 : RayRectangle := box_11000000001001001011011.half false false

private def box_1100000000100100101101100 : RayRectangle := box_110000000010010010110110.half true false

private def box_11000000001001001011011000 : RayRectangle := box_1100000000100100101101100.half false false

private def box_110000000010010010110110000 : RayRectangle := box_11000000001001001011011000.half true false

private def box_1100000000100100101101100000 : RayRectangle := box_110000000010010010110110000.half false false

private def pw374 := cornerPower qLo qHi (281/8192:ℚ) (47701428065,47701428070) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (33551887/33554432:ℚ) (9998797881578,9998797881581) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (477681/33554432:ℚ) (11835574586,11835574589) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (1153521/33554432:ℚ) (47868711364,47868711368) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (31925775/33554432:ℚ) (9241690670736,9241690670744) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw374,pw6,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (16777023/16777216:ℚ) (9999817671337,9999817671340) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (239809/16777216:ℚ) (11911732401,11911732405) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (575681/16777216:ℚ) (47726786007,47726786012) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (15961919/16777216:ℚ) (9240801979525,9240801979533) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw374,pw59,![pw379,pw380,pw381,pw382]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (35/1024:ℚ) (281/8192:ℚ) pw223.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((35/1024:ℚ):ℝ) ((281/8192:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(35/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101101100000 : Fin 3 → ℚ := ![(437/2048:ℚ), (451/2048:ℚ), (-1004471/1048576:ℚ)]

private def mixed_1100000000100100101101100000 : ℚ := (-8:ℚ)

private def form_1100000000100100101101100000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101101100000 mixed_1100000000100100101101100000

private theorem check_1100000000100100101101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101101100000) (cross:=mixed_1100000000100100101101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101101100000) (ps:=profiles) box_1100000000100100101101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt11 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap56Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1100000000100100101101100001 : RayRectangle := box_110000000010010010110110000.half false true

private def box_11000000001001001011011000010 : RayRectangle := box_1100000000100100101101100001.half true false

private def box_110000000010010010110110000100 : RayRectangle := box_11000000001001001011011000010.half false false

private def pw383 := cornerPower qLo qHi (233/16384:ℚ) (11816062910,11816062914) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (33552967/33554432:ℚ) (9999308007831,9999308007834) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (478649/33554432:ℚ) (11873611299,11873611303) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1152441/33554432:ℚ) (47797696376,47797696380) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (31924807/33554432:ℚ) (9241246550587,9241246550595) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw374,pw383,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower qLo qHi (563/16384:ℚ) (47836026485,47836026490) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (4194101/4194304:ℚ) (9999232905308,9999232905311) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (59595/4194304:ℚ) (11799426529,11799426532) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (144331/4194304:ℚ) (47942858299,47942858304) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (3990581/4194304:ℚ) (9241173601853,9241173601860) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw388,pw6,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (1048559/1048576:ℚ) (9999743039752,9999743039755) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (14929/1048576:ℚ) (11837420369,11837420373) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (36049/1048576:ℚ) (47871802714,47871802719) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (997615/1048576:ℚ) (9240729490875,9240729490882) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw388,pw383,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower (2-qHi) (2-qLo) (8192/281:ℚ) (40541389403967,40541389405427) (by decide +kernel)

private def gap57Cap : ℚ := cornerBlendUpper qHi (281/8192:ℚ) (563/16384:ℚ) pw397.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((281/8192:ℚ):ℝ) ((563/16384:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw397 (B:=(281/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (29/2048:ℚ) (233/16384:ℚ) pw42.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((29/2048:ℚ):ℝ) ((233/16384:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(29/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110110000100 : Fin 3 → ℚ := ![(103/1024:ℚ), (-7/128:ℚ), (-16006509/16777216:ℚ)]

private def mixed_110000000010010010110110000100 : ℚ := (0:ℚ)

private def form_110000000010010010110110000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110110000100 mixed_110000000010010010110110000100

private theorem check_110000000010010010110110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110110000100) (cross:=mixed_110000000010010010110110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110110000100) (ps:=profiles) box_110000000010010010110110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_110000000010010010110110000101 : RayRectangle := box_11000000001001001011011000010.half false true

private theorem check_110000000010010010110110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110110000101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110110000101) (main:=2) ![⟨(47903378172,47903378177),
    (1392087847170,1392087847223),
    (1393533707358,1393533707411)⟩,⟨(11775899265,11775899269),
    (828789309091,828789309132),
    (830877144841,830877144882)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9712504451578,9712504451586),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011011000010 :=
  adaptiveCornerCheck_split box_11000000001001001011011000010 false check_110000000010010010110110000100 check_110000000010010010110110000101

private def box_11000000001001001011011000011 : RayRectangle := box_1100000000100100101101100001.half true true

private theorem check_11000000001001001011011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011011000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011011000011) (main:=2) ![⟨(47836026485,47836026490),
    (1390640920716,1390640920769),
    (1393533707358,1393533707411)⟩,⟨(11856277004,11856277008),
    (830877144841,830877144882),
    (832961264874,832961264915)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240509273476,9240509273484),
    (9712139947406,9712139947414),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101100001 :=
  adaptiveCornerCheck_split box_1100000000100100101101100001 true check_11000000001001001011011000010 check_11000000001001001011011000011

private theorem check_110000000010010010110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110110000 :=
  adaptiveCornerCheck_split box_110000000010010010110110000 false check_1100000000100100101101100000 check_1100000000100100101101100001

private def box_110000000010010010110110001 : RayRectangle := box_11000000001001001011011000.half true true

private def box_1100000000100100101101100010 : RayRectangle := box_110000000010010010110110001.half false false

private def box_11000000001001001011011000100 : RayRectangle := box_1100000000100100101101100010.half true false

private def box_110000000010010010110110001000 : RayRectangle := box_11000000001001001011011000100.half false false

private def pw398 := cornerPower qLo qHi (561/16384:ℚ) (47566969670,47566969675) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (8388281/8388608:ℚ) (9999382165873,9999382165876) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (120135/8388608:ℚ) (11948046345,11948046348) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (287559/8388608:ℚ) (47652828303,47652828308) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (7981241/8388608:ℚ) (9241318581935,9241318581943) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw398,pw59,![pw399,pw400,pw401,pw402]⟩

private def pw403 := cornerPower qLo qHi (16777101/16777216:ℚ) (9999891358420,9999891358423) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (240755/16777216:ℚ) (11986294839,11986294842) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (574579/16777216:ℚ) (47582062995,47582063000) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (15961997/16777216:ℚ) (9240873550804,9240873550812) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw398,pw80,![pw403,pw404,pw405,pw406]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (35/1024:ℚ) (561/16384:ℚ) pw223.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((35/1024:ℚ):ℝ) ((561/16384:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(35/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010110110001000 : Fin 3 → ℚ := ![(335/1024:ℚ), (507/1024:ℚ), (-16137127/16777216:ℚ)]

private def mixed_110000000010010010110110001000 : ℚ := (-16:ℚ)

private def form_110000000010010010110110001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010110110001000 mixed_110000000010010010110110001000

private theorem check_110000000010010010110110001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110110001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010110110001000) (cross:=mixed_110000000010010010110110001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010110110001000) (ps:=profiles) box_110000000010010010110110001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap59Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110000000010010010110110001001 : RayRectangle := box_11000000001001001011011000100.half false true

private theorem check_110000000010010010110110001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110110001001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010110110001001) (main:=2) ![⟨(47634181358,47634181363),
    (1389192925310,1389192925363),
    (1390640920716,1390640920769)⟩,⟨(11936856357,11936856361),
    (832961264874,832961264915),
    (835041691641,835041691681)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9712504451578,9712504451586),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011011000100 :=
  adaptiveCornerCheck_split box_11000000001001001011011000100 false check_110000000010010010110110001000 check_110000000010010010110110001001

private def box_11000000001001001011011000101 : RayRectangle := box_1100000000100100101101100010.half true true

private theorem check_11000000001001001011011000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011011000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011011000101) (main:=2) ![⟨(47566969670,47566969675),
    (1387743858255,1387743858308),
    (1390640920716,1390640920769)⟩,⟨(12017636968,12017636972),
    (835041691641,835041691681),
    (837118447359,837118447400)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240509273476,9240509273484),
    (9712139947406,9712139947414),
    (9713233430807,9713233430815)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101100010 :=
  adaptiveCornerCheck_split box_1100000000100100101101100010 true check_11000000001001001011011000100 check_11000000001001001011011000101

private def box_1100000000100100101101100011 : RayRectangle := box_110000000010010010110110001.half false true

private theorem check_1100000000100100101101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101100011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101101100011) (main:=2) ![⟨(47836026485,47836026490),
    (1390640920716,1390640920769),
    (1393533707358,1393533707411)⟩,⟨(11977221528,11977221531),
    (832961264874,832961264915),
    (837118447359,837118447400)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9239099927995,9239099928003),
    (9711410909941,9711410909949),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110110001 :=
  adaptiveCornerCheck_split box_110000000010010010110110001 false check_1100000000100100101101100010 check_1100000000100100101101100011

private theorem check_11000000001001001011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011011000 :=
  adaptiveCornerCheck_split box_11000000001001001011011000 true check_110000000010010010110110000 check_110000000010010010110110001

private def box_11000000001001001011011001 : RayRectangle := box_1100000000100100101101100.half false true

private theorem check_11000000001001001011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011011001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011011001) (main:=2) ![⟨(48240660864,48240660869),
    (1393533707358,1393533707411),
    (1399306538762,1399306538815)⟩,⟨(11896541501,11896541505),
    (828789309091,828789309132),
    (837118447359,837118447400)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9709952718505,9709952718513),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101100 :=
  adaptiveCornerCheck_split box_1100000000100100101101100 false check_11000000001001001011011000 check_11000000001001001011011001

private def box_1100000000100100101101101 : RayRectangle := box_110000000010010010110110.half true true

private theorem check_1100000000100100101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101101101) (main:=2) ![⟨(47970764827,47970764832),
    (1387743858255,1387743858308),
    (1399306538762,1399306538815)⟩,⟨(12220466670,12220466674),
    (837118447359,837118447400),
    (845389196257,845389196298)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9708494371681,9708494371689),
    (9712868946045,9712868946053)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110110 :=
  adaptiveCornerCheck_split box_110000000010010010110110 true check_1100000000100100101101100 check_1100000000100100101101101

private def box_110000000010010010110111 : RayRectangle := box_11000000001001001011011.half false true

private theorem check_110000000010010010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010010110111) (main:=2) ![(4835/1048576:ℚ), (577/524288:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (327/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011011 :=
  adaptiveCornerCheck_split box_11000000001001001011011 false check_110000000010010010110110 check_110000000010010010110111

private theorem check_1100000000100100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101101 :=
  adaptiveCornerCheck_split box_1100000000100100101101 true check_11000000001001001011010 check_11000000001001001011011

private theorem check_110000000010010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010110 :=
  adaptiveCornerCheck_split box_110000000010010010110 false check_1100000000100100101100 check_1100000000100100101101

private def box_110000000010010010111 : RayRectangle := box_11000000001001001011.half true true

private def box_1100000000100100101110 : RayRectangle := box_110000000010010010111.half false false

private def box_11000000001001001011100 : RayRectangle := box_1100000000100100101110.half true false

private def box_110000000010010010111000 : RayRectangle := box_11000000001001001011100.half false false

private def box_1100000000100100101110000 : RayRectangle := box_110000000010010010111000.half true false

private def box_11000000001001001011100000 : RayRectangle := box_1100000000100100101110000.half false false

private def pw407 := cornerPower qLo qHi (61/4096:ℚ) (12712348295,12712348298) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (8387001/8388608:ℚ) (9996963868112,9996963868115) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (126535/8388608:ℚ) (12972501310,12972501313) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (280135/8388608:ℚ) (45717677010,45717677015) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (7983545/8388608:ℚ) (9245547231045,9245547231053) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw407,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (137/4096:ℚ) (45831800288,45831800293) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (33547491/33554432:ℚ) (9996721577911,9996721577914) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (498461/33554432:ℚ) (12661944401,12661944405) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (1129245/33554432:ℚ) (46281871930,46281871934) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (31933667/33554432:ℚ) (9245311828492,9245311828500) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw412,pw28,![pw413,pw414,pw415,pw416]⟩

private def pw417 := cornerPower qLo qHi (33551753/33554432:ℚ) (9998734588805,9998734588808) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (502391/33554432:ℚ) (12820535937,12820535940) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (1124983/33554432:ℚ) (46005320918,46005320923) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (31929737/33554432:ℚ) (9243508525595,9243508525602) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw412,pw407,![pw417,pw418,pw419,pw420]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (137/4096:ℚ) pw21.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((137/4096:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw421 := cornerPower (2-qHi) (2-qLo) (1024/15:ℚ) (57711902464583,57711902467185) (by decide +kernel)

private def gap61Cap : ℚ := cornerBlendUpper qHi (15/1024:ℚ) (61/4096:ℚ) pw421.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((15/1024:ℚ):ℝ) ((61/4096:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw421 (B:=(15/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011100000 : Fin 3 → ℚ := ![(7/32:ℚ), (1067/4096:ℚ), (-16076155/16777216:ℚ)]

private def mixed_11000000001001001011100000 : ℚ := (-9:ℚ)

private def form_11000000001001001011100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011100000 mixed_11000000001001001011100000

private theorem check_11000000001001001011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011100000) (cross:=mixed_11000000001001001011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011100000) (ps:=profiles) box_11000000001001001011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_11000000001001001011100001 : RayRectangle := box_1100000000100100101110000.half false true

private def box_110000000010010010111000010 : RayRectangle := box_11000000001001001011100001.half true false

private def pw422 := cornerPower qLo qHi (121/8192:ℚ) (12547592258,12547592262) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (33549623/33554432:ℚ) (9997728536975,9997728536978) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (500425/33554432:ℚ) (12741108746,12741108749) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (1127113/33554432:ℚ) (46143455072,46143455077) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (31931703/33554432:ℚ) (9244410619670,9244410619678) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw412,pw422,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (33553359/33554432:ℚ) (9999493167143,9999493167146) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (496689/33554432:ℚ) (12590675525,12590675529) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (1131569/33554432:ℚ) (46432928325,46432928330) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (31927247/33554432:ℚ) (9242366042092,9242366042100) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw33,pw422,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower (2-qHi) (2-qLo) (4096/137:ℚ) (40968086372850,40968086374337) (by decide +kernel)

private def gap62Cap : ℚ := cornerBlendUpper qHi (137/4096:ℚ) (69/2048:ℚ) pw431.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((137/4096:ℚ):ℝ) ((69/2048:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw431 (B:=(137/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (15/1024:ℚ) (121/8192:ℚ) pw421.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((15/1024:ℚ):ℝ) ((121/8192:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw421 (B:=(15/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010111000010 : Fin 3 → ℚ := ![(965/4096:ℚ), (601/2048:ℚ), (-1005343/1048576:ℚ)]

private def mixed_110000000010010010111000010 : ℚ := (-10:ℚ)

private def form_110000000010010010111000010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010111000010 mixed_110000000010010010111000010

private theorem check_110000000010010010111000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010111000010) (cross:=mixed_110000000010010010111000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010111000010) (ps:=profiles) box_110000000010010010111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt6 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_110000000010010010111000011 : RayRectangle := box_11000000001001001011100001.half true true

private def box_1100000000100100101110000110 : RayRectangle := box_110000000010010010111000011.half false false

private def pw432 := cornerPower qLo qHi (275/8192:ℚ) (46097198781,46097198786) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (33551493/33554432:ℚ) (9998611782355,9998611782358) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (498555/33554432:ℚ) (12665729176,12665729179) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1129339/33554432:ℚ) (46287978258,46287978263) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (31929477/33554432:ℚ) (9243389227691,9243389227699) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw432,pw422,![pw433,pw434,pw435,pw436]⟩

private def pw437 := cornerPower qLo qHi (33553625/33554432:ℚ) (9999618811683,9999618811686) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (500519/33554432:ℚ) (12744902236,12744902239) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (1127207/33554432:ℚ) (46149554654,46149554659) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (31927513/33554432:ℚ) (9242488088044,9242488088052) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw432,pw407,![pw437,pw438,pw439,pw440]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (137/4096:ℚ) (275/8192:ℚ) pw431.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((137/4096:ℚ):ℝ) ((275/8192:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw431 (B:=(137/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw441 := cornerPower (2-qHi) (2-qLo) (8192/121:ℚ) (57513466463925,57513466466512) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (121/8192:ℚ) (61/4096:ℚ) pw441.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((121/8192:ℚ):ℝ) ((61/4096:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw441 (B:=(121/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101110000110 : Fin 3 → ℚ := ![(105/512:ℚ), (233/1024:ℚ), (-16068605/16777216:ℚ)]

private def mixed_1100000000100100101110000110 : ℚ := (-8:ℚ)

private def form_1100000000100100101110000110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101110000110 mixed_1100000000100100101110000110

private theorem check_1100000000100100101110000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101110000110) (cross:=mixed_1100000000100100101110000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101110000110) (ps:=profiles) box_1100000000100100101110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt82 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1100000000100100101110000111 : RayRectangle := box_110000000010010010111000011.half false true

private def box_11000000001001001011100001110 : RayRectangle := box_1100000000100100101110000111.half true false

private def box_110000000010010010111000011100 : RayRectangle := box_11000000001001001011100001110.half false false

private def pw442 := cornerPower qLo qHi (243/16384:ℚ) (12629871124,12629871128) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (33552559/33554432:ℚ) (9999115292340,9999115292343) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (499537/33554432:ℚ) (12705292945,12705292948) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (1128273/33554432:ℚ) (46218747330,46218747335) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (31928495/33554432:ℚ) (9242938653815,9242938653823) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw432,pw442,![pw443,pw444,pw445,pw446]⟩

private def pw447 := cornerPower qLo qHi (551/16384:ℚ) (46230110009,46230110013) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (16776213/16777216:ℚ) (9999052471165,9999052471168) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (248811/16777216:ℚ) (12628181772,12628181775) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (565227/16777216:ℚ) (46360432384,46360432388) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (15964181/16777216:ℚ) (9242877629666,9242877629674) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw447,pw422,![pw448,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (33553493/33554432:ℚ) (9999556461688,9999556461691) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (498603/33554432:ℚ) (12667661988,12667661991) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1129387/33554432:ℚ) (46291096498,46291096502) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw447,pw442,![pw452,pw453,pw454,pw228]⟩

private def pw455 := cornerPower (2-qHi) (2-qLo) (8192/275:ℚ) (40906190332474,40906190333957) (by decide +kernel)

private def gap66Cap : ℚ := cornerBlendUpper qHi (275/8192:ℚ) (551/16384:ℚ) pw455.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((275/8192:ℚ):ℝ) ((551/16384:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw455 (B:=(275/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (121/8192:ℚ) (243/16384:ℚ) pw441.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((121/8192:ℚ):ℝ) ((243/16384:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw441 (B:=(121/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010111000011100 : Fin 3 → ℚ := ![(333/1024:ℚ), (127/256:ℚ), (-16136255/16777216:ℚ)]

private def mixed_110000000010010010111000011100 : ℚ := (-16:ℚ)

private def form_110000000010010010111000011100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010111000011100 mixed_110000000010010010111000011100

private theorem check_110000000010010010111000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010111000011100) (cross:=mixed_110000000010010010111000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010111000011100) (ps:=profiles) box_110000000010010010111000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_110000000010010010111000011101 : RayRectangle := box_11000000001001001011100001110.half false true

private def box_1100000000100100101110000111010 : RayRectangle := box_110000000010010010111000011101.half true false

private def pw456 := cornerPower qLo qHi (485/32768:ℚ) (12588706882,12588706885) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (524265/524288:ℚ) (9999304701426,9999304701429) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (7783/524288:ℚ) (12647896072,12647896075) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (17655/524288:ℚ) (46325727162,46325727167) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (498873/524288:ℚ) (9242652805140,9242652805148) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw447,pw456,![pw457,pw458,pw459,pw460]⟩

private def pw461 := cornerPower qLo qHi (33553893/33554432:ℚ) (9999745401508,9999745401511) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (497179/33554432:ℚ) (12610368206,12610368209) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (1131035/33554432:ℚ) (46398203079,46398203084) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (31926757/33554432:ℚ) (9242141222159,9242141222167) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw33,pw456,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower (2-qHi) (2-qLo) (16384/551:ℚ) (40875361614460,40875361615941) (by decide +kernel)

private def gap68Cap : ℚ := cornerBlendUpper qHi (551/16384:ℚ) (69/2048:ℚ) pw465.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((551/16384:ℚ):ℝ) ((69/2048:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw465 (B:=(551/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (121/8192:ℚ) (485/32768:ℚ) pw441.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((121/8192:ℚ):ℝ) ((485/32768:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw441 (B:=(121/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101110000111010 : Fin 3 → ℚ := ![(91/1024:ℚ), (-11/256:ℚ), (-16002671/16777216:ℚ)]

private def mixed_1100000000100100101110000111010 : ℚ := (0:ℚ)

private def form_1100000000100100101110000111010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101110000111010 mixed_1100000000100100101110000111010

private theorem check_1100000000100100101110000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101110000111010) (cross:=mixed_1100000000100100101110000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101110000111010) (ps:=profiles) box_1100000000100100101110000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt90 pt84 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_1100000000100100101110000111011 : RayRectangle := box_110000000010010010111000011101.half true true

private def box_11000000001001001011100001110110 : RayRectangle := box_1100000000100100101110000111011.half false false

private def pw466 := cornerPower qLo qHi (1103/32768:ℚ) (46296618571,46296618576) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (33553427/33554432:ℚ) (9999525286745,9999525286748) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (497645/33554432:ℚ) (12629106883,12629106886) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (1130477/33554432:ℚ) (46361927393,46361927398) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (31927315/33554432:ℚ) (9242397241753,9242397241761) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw466,pw456,![pw467,pw468,pw469,pw470]⟩

private def pw471 := cornerPower qLo qHi (4194245/4194304:ℚ) (9999777049056,9999777049059) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (62267/4194304:ℚ) (12648861962,12648861965) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (141243/4194304:ℚ) (46327286741,46327286746) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (3990853/4194304:ℚ) (9242171962725,9242171962733) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw466,pw442,![pw471,pw472,pw473,pw474]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (551/16384:ℚ) (1103/32768:ℚ) pw465.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((551/16384:ℚ):ℝ) ((1103/32768:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw465 (B:=(551/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw475 := cornerPower (2-qHi) (2-qLo) (32768/485:ℚ) (57464219750425,57464219753009) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (485/32768:ℚ) (243/16384:ℚ) pw475.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((485/32768:ℚ):ℝ) ((243/16384:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw475 (B:=(485/32768:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011100001110110 : Fin 3 → ℚ := ![(45/512:ℚ), (-21/512:ℚ), (-16002605/16777216:ℚ)]

private def mixed_11000000001001001011100001110110 : ℚ := (0:ℚ)

private def form_11000000001001001011100001110110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011100001110110 mixed_11000000001001001011100001110110

private theorem check_11000000001001001011100001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011100001110110) (cross:=mixed_11000000001001001011100001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011100001110110) (ps:=profiles) box_11000000001001001011100001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt89 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_11000000001001001011100001110111 : RayRectangle := box_1100000000100100101110000111011.half false true

private theorem check_11000000001001001011100001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100001110111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011100001110111) (main:=2) ![⟨(46329886083,46329886088),
    (1375383134526,1375383134579),
    (1376112414902,1376112414954)⟩,⟨(12609282803,12609282807),
    (850529375577,850529375618),
    (851554767573,851554767615)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242388524197,9242388524205),
    (9713233430807,9713233430815),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101110000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110000111011 :=
  adaptiveCornerCheck_split box_1100000000100100101110000111011 false check_11000000001001001011100001110110 check_11000000001001001011100001110111

private theorem check_110000000010010010111000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000011101 :=
  adaptiveCornerCheck_split box_110000000010010010111000011101 true check_1100000000100100101110000111010 check_1100000000100100101110000111011

private theorem check_11000000001001001011100001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100001110 :=
  adaptiveCornerCheck_split box_11000000001001001011100001110 false check_110000000010010010111000011100 check_110000000010010010111000011101

private def box_11000000001001001011100001111 : RayRectangle := box_1100000000100100101110000111.half true true

private def box_110000000010010010111000011110 : RayRectangle := box_11000000001001001011100001111.half false false

private def box_1100000000100100101110000111100 : RayRectangle := box_110000000010010010111000011110.half true false

private def pw476 := cornerPower qLo qHi (487/32768:ℚ) (12671084942,12671084946) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (8388273/8388608:ℚ) (9999367050842,9999367050845) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (125007/8388608:ℚ) (12725091902,12725091906) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (281935/8388608:ℚ) (46184146210,46184146215) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (7982001/8388608:ℚ) (9242713369916,9242713369924) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw432,pw476,![pw477,pw478,pw479,pw480]⟩

private def pw481 := cornerPower qLo qHi (33554027/33554432:ℚ) (9999808696642,9999808696645) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (499093/33554432:ℚ) (12687399002,12687399005) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (1128853/33554432:ℚ) (46256410446,46256410451) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (31926891/33554432:ℚ) (9242202703328,9242202703336) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw447,pw476,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower (2-qHi) (2-qLo) (16384/243:ℚ) (57415116510061,57415116512641) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (243/16384:ℚ) (487/32768:ℚ) pw485.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((243/16384:ℚ):ℝ) ((487/32768:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw485 (B:=(243/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101110000111100 : Fin 3 → ℚ := ![(9/16:ℚ), (529/512:ℚ), (-16269905/16777216:ℚ)]

private def mixed_1100000000100100101110000111100 : ℚ := (-32:ℚ)

private def form_1100000000100100101110000111100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101110000111100 mixed_1100000000100100101110000111100

private theorem check_1100000000100100101110000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101110000111100) (cross:=mixed_1100000000100100101110000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101110000111100) (ps:=profiles) box_1100000000100100101110000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt94 pt89 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap66Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_1100000000100100101110000111101 : RayRectangle := box_110000000010010010111000011110.half true true

private theorem check_1100000000100100101110000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110000111101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110000111101) (main:=2) ![⟨(46163636741,46163636746),
    (1373193645193,1373193645245),
    (1374653579684,1374653579737)⟩,⟨(12691710429,12691710433),
    (852579284272,852579284313),
    (853602928214,853602928255)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242623440453,9242623440461),
    (9713233430807,9713233430815),
    (9713780139756,9713780139764)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000011110 :=
  adaptiveCornerCheck_split box_110000000010010010111000011110 true check_1100000000100100101110000111100 check_1100000000100100101110000111101

private def box_110000000010010010111000011111 : RayRectangle := box_11000000001001001011100001111.half false true

private theorem check_110000000010010010111000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000011111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111000011111) (main:=2) ![⟨(46296618571,46296618576),
    (1374653579684,1374653579737),
    (1376112414902,1376112414954)⟩,⟨(12671084942,12671084946),
    (851554767573,851554767615),
    (853602928214,853602928255)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241918698294,9241918698302),
    (9712868946045,9712868946053),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011100001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100001111 :=
  adaptiveCornerCheck_split box_11000000001001001011100001111 false check_110000000010010010111000011110 check_110000000010010010111000011111

private theorem check_1100000000100100101110000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110000111 :=
  adaptiveCornerCheck_split box_1100000000100100101110000111 true check_11000000001001001011100001110 check_11000000001001001011100001111

private theorem check_110000000010010010111000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000011 :=
  adaptiveCornerCheck_split box_110000000010010010111000011 false check_1100000000100100101110000110 check_1100000000100100101110000111

private theorem check_11000000001001001011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100001 :=
  adaptiveCornerCheck_split box_11000000001001001011100001 true check_110000000010010010111000010 check_110000000010010010111000011

private theorem check_1100000000100100101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110000 :=
  adaptiveCornerCheck_split box_1100000000100100101110000 false check_11000000001001001011100000 check_11000000001001001011100001

private def box_1100000000100100101110001 : RayRectangle := box_110000000010010010111000.half true true

private def box_11000000001001001011100010 : RayRectangle := box_1100000000100100101110001.half false false

private def box_110000000010010010111000100 : RayRectangle := box_11000000001001001011100010.half true false

private def pw486 := cornerPower qLo qHi (123/8192:ℚ) (12877896202,12877896206) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (16775063/16777216:ℚ) (9997966112981,9997966112984) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (254057/16777216:ℚ) (13052782547,13052782550) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (559209/16777216:ℚ) (45580531850,45580531855) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (15966103/16777216:ℚ) (9244641425155,9244641425163) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw486,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (33553881/33554432:ℚ) (9999739733294,9999739733297) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (504359/33554432:ℚ) (12900226233,12900226237) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (1122855/33554432:ℚ) (45867469158,45867469163) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (31927769/33554432:ℚ) (9242605546364,9242605546372) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw412,pw486,![pw491,pw492,pw493,pw494]⟩

private def pw495 := cornerPower (2-qHi) (2-qLo) (4096/61:ℚ) (57317337606077,57317337608651) (by decide +kernel)

private def gap73Cap : ℚ := cornerBlendUpper qHi (61/4096:ℚ) (123/8192:ℚ) pw495.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((61/4096:ℚ):ℝ) ((123/8192:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw495 (B:=(61/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010111000100 : Fin 3 → ℚ := ![(1079/4096:ℚ), (371/1024:ℚ), (-2012699/2097152:ℚ)]

private def mixed_110000000010010010111000100 : ℚ := (-12:ℚ)

private def form_110000000010010010111000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010111000100 mixed_110000000010010010111000100

private theorem check_110000000010010010111000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010111000100) (cross:=mixed_110000000010010010111000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010111000100) (ps:=profiles) box_110000000010010010111000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt96 pt82 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap60Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_110000000010010010111000101 : RayRectangle := box_11000000001001001011100010.half true true

private def box_1100000000100100101110001010 : RayRectangle := box_110000000010010010111000101.half false false

private def pw496 := cornerPower qLo qHi (31/2048:ℚ) (13044233302,13044233306) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (33552247/33554432:ℚ) (9998967922595,9998967922598) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (510089/33554432:ℚ) (13133287243,13133287247) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (1116297/33554432:ℚ) (45443603341,45443603346) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (31930231/33554432:ℚ) (9243735193176,9243735193184) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw0,pw496,![pw497,pw498,pw499,pw500]⟩

private def pw501 := cornerPower qLo qHi (273/8192:ℚ) (45566967791,45566967796) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (33552005/33554432:ℚ) (9998853617127,9998853617130) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (506235/33554432:ℚ) (12976360707,12976360711) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (1120635/33554432:ℚ) (45723820429,45723820434) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (31929989/33554432:ℚ) (9243624153335,9243624153343) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw501,pw486,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (2097133/2097152:ℚ) (9999856404266,9999856404269) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (31763/2097152:ℚ) (13056610021,13056610025) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (69907/2097152:ℚ) (45586603864,45586603869) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (1995501/2097152:ℚ) (9242718875812,9242718875820) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw501,pw496,![pw506,pw507,pw508,pw509]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (273/8192:ℚ) pw21.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((273/8192:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw510 := cornerPower (2-qHi) (2-qLo) (8192/123:ℚ) (57123470483076,57123470485636) (by decide +kernel)

private def gap75Cap : ℚ := cornerBlendUpper qHi (123/8192:ℚ) (31/2048:ℚ) pw510.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((123/8192:ℚ):ℝ) ((31/2048:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw510 (B:=(123/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101110001010 : Fin 3 → ℚ := ![(415/2048:ℚ), (471/2048:ℚ), (-16067851/16777216:ℚ)]

private def mixed_1100000000100100101110001010 : ℚ := (-8:ℚ)

private def form_1100000000100100101110001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101110001010 mixed_1100000000100100101110001010

private theorem check_1100000000100100101110001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101110001010) (cross:=mixed_1100000000100100101110001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101110001010) (ps:=profiles) box_1100000000100100101110001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_1100000000100100101110001011 : RayRectangle := box_110000000010010010111000101.half false true

private def box_11000000001001001011100010110 : RayRectangle := box_1100000000100100101110001011.half true false

private def box_110000000010010010111000101100 : RayRectangle := box_11000000001001001011100010110.half false false

private def pw511 := cornerPower qLo qHi (247/16384:ℚ) (12960966269,12960966273) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (16776533/16777216:ℚ) (9999354769885,9999354769888) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (253611/16777216:ℚ) (13016482876,13016482880) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (559787/16777216:ℚ) (45655225438,45655225442) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (15964501/16777216:ℚ) (9243171281067,9243171281075) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw501,pw511,![pw512,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (547/16384:ℚ) (45699313237,45699313241) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (505297/33554432:ℚ) (12938272802,12938272805) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (1121745/33554432:ℚ) (45795624007,45795624011) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (31928879/33554432:ℚ) (9243114844671,9243114844679) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw516,pw486,![pw137,pw517,pw518,pw519]⟩

private def pw520 := cornerPower qLo qHi (33554005/33554432:ℚ) (9999798304893,9999798304896) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (506283/33554432:ℚ) (12978310879,12978310883) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (1120683/33554432:ℚ) (45726924589,45726924593) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (31927893/33554432:ℚ) (9242662440436,9242662440444) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw516,pw511,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower (2-qHi) (2-qLo) (8192/273:ℚ) (41030302895354,41030302896845) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (273/8192:ℚ) (547/16384:ℚ) pw524.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((273/8192:ℚ):ℝ) ((547/16384:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw524 (B:=(273/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap77Cap : ℚ := cornerBlendUpper qHi (123/8192:ℚ) (247/16384:ℚ) pw510.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((123/8192:ℚ):ℝ) ((247/16384:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw510 (B:=(123/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010111000101100 : Fin 3 → ℚ := ![(83/256:ℚ), (509/1024:ℚ), (-16135951/16777216:ℚ)]

private def mixed_110000000010010010111000101100 : ℚ := (-16:ℚ)

private def form_110000000010010010111000101100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010111000101100 mixed_110000000010010010111000101100

private theorem check_110000000010010010111000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010111000101100) (cross:=mixed_110000000010010010111000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010111000101100) (ps:=profiles) box_110000000010010010111000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_110000000010010010111000101101 : RayRectangle := box_11000000001001001011100010110.half false true

private def box_1100000000100100101110001011010 : RayRectangle := box_110000000010010010111000101101.half true false

private def box_11000000001001001011100010110100 : RayRectangle := box_1100000000100100101110001011010.half false false

private def pw525 := cornerPower qLo qHi (493/32768:ℚ) (12919406594,12919406598) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (16776737/16777216:ℚ) (9999547487080,9999547487083) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (252895/16777216:ℚ) (12958286133,12958286137) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (560607/16777216:ℚ) (45761269540,45761269544) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (15964193/16777216:ℚ) (9242888641532,9242888641540) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw516,pw525,![pw526,pw527,pw528,pw529]⟩

private def pw530 := cornerPower qLo qHi (1095/32768:ℚ) (45765539068,45765539073) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (8388353/8388608:ℚ) (9999518201535,9999518201538) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (126207/8388608:ℚ) (12919244348,12919244352) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (280575/8388608:ℚ) (45831541387,45831541391) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (7982081/8388608:ℚ) (9242860194223,9242860194231) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw530,pw486,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower qLo qHi (505321/33554432:ℚ) (12939246817,12939246821) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (1121769/33554432:ℚ) (45797176976,45797176980) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (31927831/33554432:ℚ) (9242633993384,9242633993392) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw530,pw525,![pw156,pw535,pw536,pw537]⟩

private def pw538 := cornerPower (2-qHi) (2-qLo) (16384/547:ℚ) (40999154397015,40999154398504) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (547/16384:ℚ) (1095/32768:ℚ) pw538.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((547/16384:ℚ):ℝ) ((1095/32768:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw538 (B:=(547/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap79Cap : ℚ := cornerBlendUpper qHi (123/8192:ℚ) (493/32768:ℚ) pw510.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((123/8192:ℚ):ℝ) ((493/32768:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw510 (B:=(123/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011100010110100 : Fin 3 → ℚ := ![(43/512:ℚ), (-19/512:ℚ), (-16001389/16777216:ℚ)]

private def mixed_11000000001001001011100010110100 : ℚ := (0:ℚ)

private def form_11000000001001001011100010110100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011100010110100 mixed_11000000001001001011100010110100

private theorem check_11000000001001001011100010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011100010110100) (cross:=mixed_11000000001001001011100010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011100010110100) (ps:=profiles) box_11000000001001001011100010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_11000000001001001011100010110101 : RayRectangle := box_1100000000100100101110001011010.half false true

private theorem check_11000000001001001011100010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100010110101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011100010110101) (main:=2) ![⟨(45798665256,45798665260),
    (1369538981044,1369538981097),
    (1370270467059,1370270467112)⟩,⟨(12898645235,12898645239),
    (857688826832,857688826873),
    (858708144691,858708144733)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242858358914,9242858358922),
    (9713415669549,9713415669557),
    (9713780139756,9713780139764)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101110001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001011010 :=
  adaptiveCornerCheck_split box_1100000000100100101110001011010 false check_11000000001001001011100010110100 check_11000000001001001011100010110101

private def box_1100000000100100101110001011011 : RayRectangle := box_110000000010010010111000101101.half true true

private theorem check_1100000000100100101110001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001011011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110001011011) (main:=2) ![⟨(45765539068,45765539073),
    (1368807217721,1368807217774),
    (1370270467059,1370270467112)⟩,⟨(12940180274,12940180278),
    (858708144691,858708144733),
    (859726604787,859726604829)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242623440453,9242623440461),
    (9713233430807,9713233430815),
    (9713780139756,9713780139764)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000101101 :=
  adaptiveCornerCheck_split box_110000000010010010111000101101 true check_1100000000100100101110001011010 check_1100000000100100101110001011011

private theorem check_11000000001001001011100010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100010110 :=
  adaptiveCornerCheck_split box_11000000001001001011100010110 false check_110000000010010010111000101100 check_110000000010010010111000101101

private def box_11000000001001001011100010111 : RayRectangle := box_1100000000100100101110001011.half true true

private def box_110000000010010010111000101110 : RayRectangle := box_11000000001001001011100010111.half false false

private def box_1100000000100100101110001011100 : RayRectangle := box_110000000010010010111000101110.half true false

private def box_11000000001001001011100010111000 : RayRectangle := box_1100000000100100101110001011100.half false false

private def pw539 := cornerPower qLo qHi (495/32768:ℚ) (13002575186,13002575189) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (33553597/33554432:ℚ) (9999605585915,9999605585918) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (507715/33554432:ℚ) (13036540750,13036540754) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (1119043/33554432:ℚ) (45620909889,45620909894) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (31928509/33554432:ℚ) (9242945077418,9242945077426) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw501,pw539,![pw540,pw541,pw542,pw543]⟩

private def pw544 := cornerPower qLo qHi (1093/32768:ℚ) (45633122806,45633122811) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (262137/262144:ℚ) (9999576772656,9999576772659) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (3959/262144:ℚ) (12997371380,12997371383) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (8751/262144:ℚ) (45691037497,45691037501) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (249441/262144:ℚ) (9242917088873,9242917088881) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw544,pw511,![pw545,pw546,pw547,pw548]⟩

private def pw549 := cornerPower qLo qHi (33554067/33554432:ℚ) (9999827590741,9999827590744) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (507245/33554432:ℚ) (13017418385,13017418389) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (1119597/33554432:ℚ) (45656712014,45656712018) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (31927955/33554432:ℚ) (9242690887520,9242690887528) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw544,pw539,![pw549,pw550,pw551,pw552]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (273/8192:ℚ) (1093/32768:ℚ) pw524.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((273/8192:ℚ):ℝ) ((1093/32768:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw524 (B:=(273/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw553 := cornerPower (2-qHi) (2-qLo) (16384/247:ℚ) (57027371226145,57027371228698) (by decide +kernel)

private def gap81Cap : ℚ := cornerBlendUpper qHi (247/16384:ℚ) (495/32768:ℚ) pw553.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((247/16384:ℚ):ℝ) ((495/32768:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw553 (B:=(247/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011100010111000 : Fin 3 → ℚ := ![(21/256:ℚ), (-19/512:ℚ), (-2000037/2097152:ℚ)]

private def mixed_11000000001001001011100010111000 : ℚ := (0:ℚ)

private def form_11000000001001001011100010111000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011100010111000 mixed_11000000001001001011100010111000

private theorem check_11000000001001001011100010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011100010111000) (cross:=mixed_11000000001001001011100010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011100010111000) (ps:=profiles) box_11000000001001001011100010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_11000000001001001011100010111001 : RayRectangle := box_1100000000100100101110001011100.half false true

private theorem check_11000000001001001011100010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100010111001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011100010111001) (main:=2) ![⟨(45666213596,45666213600),
    (1368075176732,1368075176785),
    (1368807217721,1368807217774)⟩,⟨(12981764575,12981764579),
    (859726604787,859726604829),
    (860744209575,860744209617)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242858358914,9242858358922),
    (9713415669549,9713415669557),
    (9713780139756,9713780139764)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101110001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001011100 :=
  adaptiveCornerCheck_split box_1100000000100100101110001011100 false check_11000000001001001011100010111000 check_11000000001001001011100010111001

private def box_1100000000100100101110001011101 : RayRectangle := box_110000000010010010111000101110.half true true

private theorem check_1100000000100100101110001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110001011101) (main:=2) ![⟨(45633122806,45633122811),
    (1367342857717,1367342857770),
    (1368807217721,1368807217774)⟩,⟨(13023398097,13023398100),
    (860744209575,860744209617),
    (861760961500,861760961542)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242623440453,9242623440461),
    (9713233430807,9713233430815),
    (9713780139756,9713780139764)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000101110 :=
  adaptiveCornerCheck_split box_110000000010010010111000101110 true check_1100000000100100101110001011100 check_1100000000100100101110001011101

private def box_110000000010010010111000101111 : RayRectangle := box_11000000001001001011100010111.half false true

private theorem check_110000000010010010111000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000101111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111000101111) (main:=2) ![⟨(45765539068,45765539073),
    (1368807217721,1368807217774),
    (1370270467059,1370270467112)⟩,⟨(13002575186,13002575189),
    (859726604787,859726604829),
    (861760961500,861760961542)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241918698294,9241918698302),
    (9712868946045,9712868946053),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011100010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100010111 :=
  adaptiveCornerCheck_split box_11000000001001001011100010111 false check_110000000010010010111000101110 check_110000000010010010111000101111

private theorem check_1100000000100100101110001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001011 :=
  adaptiveCornerCheck_split box_1100000000100100101110001011 true check_11000000001001001011100010110 check_11000000001001001011100010111

private theorem check_110000000010010010111000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000101 :=
  adaptiveCornerCheck_split box_110000000010010010111000101 false check_1100000000100100101110001010 check_1100000000100100101110001011

private theorem check_11000000001001001011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100010 :=
  adaptiveCornerCheck_split box_11000000001001001011100010 true check_110000000010010010111000100 check_110000000010010010111000101

private def box_11000000001001001011100011 : RayRectangle := box_1100000000100100101110001.half false true

private def box_110000000010010010111000110 : RayRectangle := box_11000000001001001011100011.half true false

private def box_1100000000100100101110001100 : RayRectangle := box_110000000010010010111000110.half false false

private def box_11000000001001001011100011000 : RayRectangle := box_1100000000100100101110001100.half true false

private def box_110000000010010010111000110000 : RayRectangle := box_11000000001001001011100011000.half false false

private def pw554 := cornerPower qLo qHi (245/16384:ℚ) (12795023433,12795023436) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (33552817/33554432:ℚ) (9999237156388,9999237156391) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (503375/33554432:ℚ) (12860358304,12860358307) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (1123919/33554432:ℚ) (45936375954,45936375958) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (31928753/33554432:ℚ) (9243057031910,9243057031918) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw412,pw554,![pw555,pw556,pw557,pw558]⟩

private def pw559 := cornerPower qLo qHi (549/16384:ℚ) (45964428839,45964428844) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (33552689/33554432:ℚ) (9999176696637,9999176696640) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (501455/33554432:ℚ) (12782698440,12782698444) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (1126095/33554432:ℚ) (46077416958,46077416962) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (31928625/33554432:ℚ) (9242998301622,9242998301630) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw559,pw407,![pw560,pw561,pw562,pw563]⟩

private def pw564 := cornerPower qLo qHi (16776877/16777216:ℚ) (9999679744771,9999679744774) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (251219/16777216:ℚ) (12822436984,12822436988) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (562515/16777216:ℚ) (46008367300,46008367304) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (15963821/16777216:ℚ) (9242547275957,9242547275965) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw559,pw554,![pw564,pw565,pw566,pw567]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (137/4096:ℚ) (549/16384:ℚ) pw431.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((137/4096:ℚ):ℝ) ((549/16384:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw431 (B:=(137/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (61/4096:ℚ) (245/16384:ℚ) pw495.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((61/4096:ℚ):ℝ) ((245/16384:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw495 (B:=(61/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010111000110000 : Fin 3 → ℚ := ![(83/256:ℚ), (127/256:ℚ), (-16135705/16777216:ℚ)]

private def mixed_110000000010010010111000110000 : ℚ := (-16:ℚ)

private def form_110000000010010010111000110000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010111000110000 mixed_110000000010010010111000110000

private theorem check_110000000010010010111000110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010111000110000) (cross:=mixed_110000000010010010111000110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010111000110000) (ps:=profiles) box_110000000010010010111000110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt110 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_110000000010010010111000110001 : RayRectangle := box_11000000001001001011100011000.half false true

private def box_1100000000100100101110001100010 : RayRectangle := box_110000000010010010111000110001.half true false

private def pw568 := cornerPower qLo qHi (489/32768:ℚ) (12753661139,12753661142) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (16776611/16777216:ℚ) (9999428455709,9999428455712) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (250973/16777216:ℚ) (12802541809,12802541813) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (562781/16777216:ℚ) (46042854934,46042854938) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (15964067/16777216:ℚ) (9242773017187,9242773017195) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw559,pw568,![pw569,pw570,pw571,pw572]⟩

private def pw573 := cornerPower qLo qHi (16777079/16777216:ℚ) (9999870574864,9999870574867) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (250505/16777216:ℚ) (12764723940,12764723944) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (563337/16777216:ℚ) (46114972665,46114972670) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (15963511/16777216:ℚ) (9242262808199,9242262808207) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw432,pw568,![pw573,pw574,pw575,pw576]⟩

private def pw577 := cornerPower (2-qHi) (2-qLo) (16384/549:ℚ) (40937098468667,40937098470152) (by decide +kernel)

private def gap84Cap : ℚ := cornerBlendUpper qHi (549/16384:ℚ) (275/8192:ℚ) pw577.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((549/16384:ℚ):ℝ) ((275/8192:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw577 (B:=(549/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap85Cap : ℚ := cornerBlendUpper qHi (61/4096:ℚ) (489/32768:ℚ) pw495.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((61/4096:ℚ):ℝ) ((489/32768:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw495 (B:=(61/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101110001100010 : Fin 3 → ℚ := ![(11/128:ℚ), (-21/512:ℚ), (-16001505/16777216:ℚ)]

private def mixed_1100000000100100101110001100010 : ℚ := (0:ℚ)

private def form_1100000000100100101110001100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101110001100010 mixed_1100000000100100101110001100010

private theorem check_1100000000100100101110001100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101110001100010) (cross:=mixed_1100000000100100101110001100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101110001100010) (ps:=profiles) box_1100000000100100101110001100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt113 pt86 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_1100000000100100101110001100011 : RayRectangle := box_110000000010010010111000110001.half true true

private theorem check_1100000000100100101110001100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001100011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110001100011) (main:=2) ![⟨(46030796143,46030796147),
    (1371732608598,1371732608651),
    (1373193645193,1373193645245)⟩,⟨(12774336107,12774336111),
    (854625701930,854625701972),
    (855647607938,855647607979)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242623440453,9242623440461),
    (9713233430807,9713233430815),
    (9713780139756,9713780139764)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111000110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000110001 :=
  adaptiveCornerCheck_split box_110000000010010010111000110001 true check_1100000000100100101110001100010 check_1100000000100100101110001100011

private theorem check_11000000001001001011100011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100011000 :=
  adaptiveCornerCheck_split box_11000000001001001011100011000 false check_110000000010010010111000110000 check_110000000010010010111000110001

private def box_11000000001001001011100011001 : RayRectangle := box_1100000000100100101110001100.half true true

private def box_110000000010010010111000110010 : RayRectangle := box_11000000001001001011100011001.half false false

private def box_1100000000100100101110001100100 : RayRectangle := box_110000000010010010111000110010.half true false

private def pw578 := cornerPower qLo qHi (491/32768:ℚ) (12836435134,12836435138) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (33553349/33554432:ℚ) (9999488443676,9999488443679) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (503867/33554432:ℚ) (12880286576,12880286579) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (1123387/33554432:ℚ) (45901917784,45901917788) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (31928261/33554432:ℚ) (9242831288119,9242831288127) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw412,pw578,![pw579,pw580,pw581,pw582]⟩

private def pw583 := cornerPower qLo qHi (16777143/16777216:ℚ) (9999931036164,9999931036167) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (251465/16777216:ℚ) (12842343559,12842343563) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (562249/16777216:ℚ) (45973889204,45973889209) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (15963575/16777216:ℚ) (9242321536762,9242321536769) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw559,pw578,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower (2-qHi) (2-qLo) (16384/245:ℚ) (57220124116222,57220124118789) (by decide +kernel)

private def gap86Cap : ℚ := cornerBlendUpper qHi (245/16384:ℚ) (491/32768:ℚ) pw587.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((245/16384:ℚ):ℝ) ((491/32768:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw587 (B:=(245/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100101110001100100 : Fin 3 → ℚ := ![(87/1024:ℚ), (-5/128:ℚ), (-16001445/16777216:ℚ)]

private def mixed_1100000000100100101110001100100 : ℚ := (0:ℚ)

private def form_1100000000100100101110001100100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100101110001100100 mixed_1100000000100100101110001100100

private theorem check_1100000000100100101110001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100101110001100100) (cross:=mixed_1100000000100100101110001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100101110001100100) (ps:=profiles) box_1100000000100100101110001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt115 pt112 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap82Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_1100000000100100101110001100101 : RayRectangle := box_110000000010010010111000110010.half true true

private theorem check_1100000000100100101110001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110001100101) (main:=2) ![⟨(45898096883,45898096888),
    (1370270467059,1370270467112),
    (1371732608598,1371732608651)⟩,⟨(12857159500,12857159504),
    (856668648741,856668648782),
    (857688826832,857688826873)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242623440453,9242623440461),
    (9713233430807,9713233430815),
    (9713780139756,9713780139764)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000110010 :=
  adaptiveCornerCheck_split box_110000000010010010111000110010 true check_1100000000100100101110001100100 check_1100000000100100101110001100101

private def box_110000000010010010111000110011 : RayRectangle := box_11000000001001001011100011001.half false true

private theorem check_110000000010010010111000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000110011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111000110011) (main:=2) ![⟨(46030796143,46030796147),
    (1371732608598,1371732608651),
    (1373193645193,1373193645245)⟩,⟨(12836435134,12836435138),
    (855647607938,855647607979),
    (857688826832,857688826873)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241918698294,9241918698302),
    (9712868946045,9712868946053),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011100011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100011001 :=
  adaptiveCornerCheck_split box_11000000001001001011100011001 false check_110000000010010010111000110010 check_110000000010010010111000110011

private theorem check_1100000000100100101110001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001100 :=
  adaptiveCornerCheck_split box_1100000000100100101110001100 true check_11000000001001001011100011000 check_11000000001001001011100011001

private def box_1100000000100100101110001101 : RayRectangle := box_110000000010010010111000110.half false true

private theorem check_1100000000100100101110001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110001101) (main:=2) ![⟨(46230110009,46230110013),
    (1373193645193,1373193645245),
    (1376112414902,1376112414954)⟩,⟨(12795023433,12795023436),
    (853602928214,853602928255),
    (857688826832,857688826873)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9712139947406,9712139947414),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000110 :=
  adaptiveCornerCheck_split box_110000000010010010111000110 false check_1100000000100100101110001100 check_1100000000100100101110001101

private def box_110000000010010010111000111 : RayRectangle := box_11000000001001001011100011.half true true

private theorem check_110000000010010010111000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111000111) (main:=2) ![⟨(46097198781,46097198786),
    (1370270467059,1370270467112),
    (1376112414902,1376112414954)⟩,⟨(12960966269,12960966273),
    (857688826832,857688826873),
    (861760961500,861760961542)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240039482834,9240039482842),
    (9711410909941,9711410909949),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100011 :=
  adaptiveCornerCheck_split box_11000000001001001011100011 true check_110000000010010010111000110 check_110000000010010010111000111

private theorem check_1100000000100100101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110001 :=
  adaptiveCornerCheck_split box_1100000000100100101110001 false check_11000000001001001011100010 check_11000000001001001011100011

private theorem check_110000000010010010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111000 :=
  adaptiveCornerCheck_split box_110000000010010010111000 true check_1100000000100100101110000 check_1100000000100100101110001

private def box_110000000010010010111001 : RayRectangle := box_11000000001001001011100.half false true

private def box_1100000000100100101110010 : RayRectangle := box_110000000010010010111001.half true false

private def box_11000000001001001011100100 : RayRectangle := box_1100000000100100101110010.half false false

private def box_110000000010010010111001000 : RayRectangle := box_11000000001001001011100100.half true false

private def box_1100000000100100101110010000 : RayRectangle := box_110000000010010010111001000.half false false

private def box_11000000001001001011100100000 : RayRectangle := box_1100000000100100101110010000.half true false

private def pw588 := cornerPower qLo qHi (241/16384:ℚ) (12465512038,12465512041) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (33552291/33554432:ℚ) (9998988705459,9998988705462) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (495709/33554432:ℚ) (12551324252,12551324255) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (1132637/33554432:ℚ) (46502407577,46502407581) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (31928227/33554432:ℚ) (9242815688014,9242815688022) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw33,pw588,![pw589,pw590,pw591,pw592]⟩

private def pw593 := cornerPower qLo qHi (16777077/16777216:ℚ) (9999868685450,9999868685453) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (246923/16777216:ℚ) (12476642122,12476642125) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (567435/16777216:ℚ) (46647800308,46647800312) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (15962997/16777216:ℚ) (9241791149424,9241791149432) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw116,pw588,![pw593,pw594,pw595,pw596]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (15/1024:ℚ) (241/16384:ℚ) pw421.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((15/1024:ℚ):ℝ) ((241/16384:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw421 (B:=(15/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001011100100000 : Fin 3 → ℚ := ![(213/1024:ℚ), (231/1024:ℚ), (-8034887/8388608:ℚ)]

private def mixed_11000000001001001011100100000 : ℚ := (-8:ℚ)

private def form_11000000001001001011100100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001011100100000 mixed_11000000001001001011100100000

private theorem check_11000000001001001011100100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001011100100000) (cross:=mixed_11000000001001001011100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001011100100000) (ps:=profiles) box_11000000001001001011100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt117 pt22 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap16Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_11000000001001001011100100001 : RayRectangle := box_1100000000100100101110010000.half true true

private def box_110000000010010010111001000010 : RayRectangle := box_11000000001001001011100100001.half false false

private def pw597 := cornerPower qLo qHi (553/16384:ℚ) (46496355893,46496355898) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (33553223/33554432:ℚ) (9999428928055,9999428928058) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (494777/33554432:ℚ) (12513942582,12513942585) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (1133753/33554432:ℚ) (46575050448,46575050452) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (31927111/33554432:ℚ) (9242303642888,9242303642896) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw597,pw588,![pw598,pw599,pw600,pw601]⟩

private def pw602 := cornerPower qLo qHi (8388573/8388608:ℚ) (9999933870290,9999933870293) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (123939/8388608:ℚ) (12553210469,12553210472) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (283171/8388608:ℚ) (46505466065,46505466069) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (7981533/8388608:ℚ) (9241854464969,9241854464977) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw597,pw422,![pw602,pw603,pw604,pw605]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (69/2048:ℚ) (553/16384:ℚ) pw58.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((69/2048:ℚ):ℝ) ((553/16384:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(69/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw606 := cornerPower (2-qHi) (2-qLo) (16384/241:ℚ) (57612393183184,57612393185779) (by decide +kernel)

private def gap89Cap : ℚ := cornerBlendUpper qHi (241/16384:ℚ) (121/8192:ℚ) pw606.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((241/16384:ℚ):ℝ) ((121/8192:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw606 (B:=(241/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010111001000010 : Fin 3 → ℚ := ![(333/1024:ℚ), (127/256:ℚ), (-16136255/16777216:ℚ)]

private def mixed_110000000010010010111001000010 : ℚ := (-16:ℚ)

private def form_110000000010010010111001000010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010111001000010 mixed_110000000010010010111001000010

private theorem check_110000000010010010111001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010111001000010) (cross:=mixed_110000000010010010111001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010111001000010) (ps:=profiles) box_110000000010010010111001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt84 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap88Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_110000000010010010111001000011 : RayRectangle := box_11000000001001001011100100001.half false true

private theorem check_110000000010010010111001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111001000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111001000011) (main:=2) ![⟨(46563005501,46563005506),
    (1377570153663,1377570153715),
    (1379026798771,1379026798824)⟩,⟨(12506527296,12506527300),
    (847447922188,847447922229),
    (849503105728,849503105769)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9241918698294,9241918698302),
    (9712868946045,9712868946053),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011100100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100100001 :=
  adaptiveCornerCheck_split box_11000000001001001011100100001 false check_110000000010010010111001000010 check_110000000010010010111001000011

private theorem check_1100000000100100101110010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110010000 :=
  adaptiveCornerCheck_split box_1100000000100100101110010000 true check_11000000001001001011100100000 check_11000000001001001011100100001

private def box_1100000000100100101110010001 : RayRectangle := box_110000000010010010111001000.half false true

private theorem check_1100000000100100101110010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110010001) (main:=2) ![⟨(46763165643,46763165648),
    (1379026798771,1379026798824),
    (1381936819189,1381936819242)⟩,⟨(12465512038,12465512041),
    (845389196257,845389196298),
    (849503105728,849503105769)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9712139947406,9712139947414),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111001000 :=
  adaptiveCornerCheck_split box_110000000010010010111001000 false check_1100000000100100101110010000 check_1100000000100100101110010001

private def box_110000000010010010111001001 : RayRectangle := box_11000000001001001011100100.half true true

private theorem check_110000000010010010111001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111001001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111001001) (main:=2) ![⟨(46629690338,46629690343),
    (1376112414902,1376112414954),
    (1381936819189,1381936819242)⟩,⟨(12629871124,12629871128),
    (849503105728,849503105769),
    (853602928214,853602928255)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240039482834,9240039482842),
    (9711410909941,9711410909949),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100100 :=
  adaptiveCornerCheck_split box_11000000001001001011100100 true check_110000000010010010111001000 check_110000000010010010111001001

private def box_11000000001001001011100101 : RayRectangle := box_1100000000100100101110010.half false true

private theorem check_11000000001001001011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001011100101) (main:=2) ![(4673/1048576:ℚ), (609/524288:ℚ), (1:ℚ)] ![(2501/524288:ℚ), (1343/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110010 :=
  adaptiveCornerCheck_split box_1100000000100100101110010 false check_11000000001001001011100100 check_11000000001001001011100101

private def box_1100000000100100101110011 : RayRectangle := box_110000000010010010111001.half true true

private theorem check_1100000000100100101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100101110011) (main:=2) ![(4619/1048576:ℚ), (1251/1048576:ℚ), (1:ℚ)] ![(2501/524288:ℚ), (689/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111001 :=
  adaptiveCornerCheck_split box_110000000010010010111001 true check_1100000000100100101110010 check_1100000000100100101110011

private theorem check_11000000001001001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011100 :=
  adaptiveCornerCheck_split box_11000000001001001011100 false check_110000000010010010111000 check_110000000010010010111001

private def box_11000000001001001011101 : RayRectangle := box_1100000000100100101110.half true true

private def box_110000000010010010111010 : RayRectangle := box_11000000001001001011101.half false false

private def box_1100000000100100101110100 : RayRectangle := box_110000000010010010111010.half true false

private def box_11000000001001001011101000 : RayRectangle := box_1100000000100100101110100.half false false

private def box_110000000010010010111010000 : RayRectangle := box_11000000001001001011101000.half true false

private def box_1100000000100100101110100000 : RayRectangle := box_110000000010010010111010000.half false false

private def box_11000000001001001011101000000 : RayRectangle := box_1100000000100100101110100000.half true false

private def box_110000000010010010111010000000 : RayRectangle := box_11000000001001001011101000000.half false false

private def pw607 := cornerPower qLo qHi (249/16384:ℚ) (13127696971,13127696975) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (16776653/16777216:ℚ) (9999468132775,9999468132778) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (255539/16777216:ℚ) (13173669344,13173669348) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (557619/16777216:ℚ) (45375292848,45375292853) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (15964621/16777216:ℚ) (9243281401230,9243281401237) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw0,pw607,![pw608,pw609,pw610,pw611]⟩

private def pw612 := cornerPower qLo qHi (545/16384:ℚ) (45434764059,45434764064) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (509149/33554432:ℚ) (13094948301,13094948304) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (1117405/33554432:ℚ) (45515115156,45515115160) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (31929123/33554432:ℚ) (9243226799922,9243226799930) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw612,pw496,![pw295,pw613,pw614,pw615]⟩

private def pw616 := cornerPower qLo qHi (33554247/33554432:ℚ) (9999912614347,9999912614350) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (510137/33554432:ℚ) (13135246086,13135246090) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (1116345/33554432:ℚ) (45446700466,45446700470) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (31928135/33554432:ℚ) (9242773476013,9242773476021) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw612,pw607,![pw616,pw617,pw618,pw619]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (545/16384:ℚ) pw21.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((545/16384:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw620 := cornerPower (2-qHi) (2-qLo) (2048/31:ℚ) (56931820940495,56931820943041) (by decide +kernel)

private def gap91Cap : ℚ := cornerBlendUpper qHi (31/2048:ℚ) (249/16384:ℚ) pw620.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((31/2048:ℚ):ℝ) ((249/16384:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw620 (B:=(31/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010111010000000 : Fin 3 → ℚ := ![(83/256:ℚ), (509/1024:ℚ), (-16135951/16777216:ℚ)]

private def mixed_110000000010010010111010000000 : ℚ := (-16:ℚ)

private def form_110000000010010010111010000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010111010000000 mixed_110000000010010010111010000000

private theorem check_110000000010010010111010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010111010000000) (cross:=mixed_110000000010010010111010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010111010000000) (ps:=profiles) box_110000000010010010111010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap90Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_110000000010010010111010000001 : RayRectangle := box_11000000001001001011101000000.half false true

private theorem check_110000000010010010111010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111010000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111010000001) (main:=2) ![⟨(45500848204,45500848209),
    (1365877384168,1365877384221),
    (1367342857717,1367342857770)⟩,⟨(13085940578,13085940582),
    (861760961500,861760961542),
    (863791916475,863791916517)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242858358914,9242858358922),
    (9713233430807,9713233430815),
    (9713962371221,9713962371229)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011101000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011101000000 :=
  adaptiveCornerCheck_split box_11000000001001001011101000000 false check_110000000010010010111010000000 check_110000000010010010111010000001

private def box_11000000001001001011101000001 : RayRectangle := box_1100000000100100101110100000.half true true

private theorem check_11000000001001001011101000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011101000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001011101000001) (main:=2) ![⟨(45434764059,45434764064),
    (1364410794181,1364410794234),
    (1367342857717,1367342857770)⟩,⟨(13169502442,13169502445),
    (863791916475,863791916517),
    (865819489028,865819489070)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242388524197,9242388524205),
    (9712868946045,9712868946053),
    (9713962371221,9713962371229)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100101110100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110100000 :=
  adaptiveCornerCheck_split box_1100000000100100101110100000 true check_11000000001001001011101000000 check_11000000001001001011101000001

private def box_1100000000100100101110100001 : RayRectangle := box_110000000010010010111010000.half false true

private theorem check_1100000000100100101110100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110100001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100101110100001) (main:=2) ![⟨(45699313237,45699313241),
    (1367342857717,1367342857770),
    (1370270467059,1370270467112)⟩,⟨(13127696971,13127696975),
    (861760961500,861760961542),
    (865819489028,865819489070)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9712139947406,9712139947414),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010010111010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111010000 :=
  adaptiveCornerCheck_split box_110000000010010010111010000 false check_1100000000100100101110100000 check_1100000000100100101110100001

private def box_110000000010010010111010001 : RayRectangle := box_11000000001001001011101000.half true true

private theorem check_110000000010010010111010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111010001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010111010001) (main:=2) ![⟨(45566967791,45566967796),
    (1364410794181,1364410794234),
    (1370270467059,1370270467112)⟩,⟨(13295212906,13295212909),
    (865819489028,865819489070),
    (869864563202,869864563243)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240039482834,9240039482842),
    (9711410909941,9711410909949),
    (9713597905866,9713597905874)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001011101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011101000 :=
  adaptiveCornerCheck_split box_11000000001001001011101000 true check_110000000010010010111010000 check_110000000010010010111010001

private def box_11000000001001001011101001 : RayRectangle := box_1100000000100100101110100.half false true

private theorem check_11000000001001001011101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011101001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001011101001) (main:=2) ![(2283/524288:ℚ), (321/262144:ℚ), (1:ℚ)] ![(4889/1048576:ℚ), (1413/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100101110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110100 :=
  adaptiveCornerCheck_split box_1100000000100100101110100 false check_11000000001001001011101000 check_11000000001001001011101001

private def box_1100000000100100101110101 : RayRectangle := box_110000000010010010111010.half true true

private theorem check_1100000000100100101110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100101110101) (main:=2) ![(4513/1048576:ℚ), (1317/1048576:ℚ), (1:ℚ)] ![(4889/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111010 :=
  adaptiveCornerCheck_split box_110000000010010010111010 true check_1100000000100100101110100 check_1100000000100100101110101

private def box_110000000010010010111011 : RayRectangle := box_11000000001001001011101.half false true

private theorem check_110000000010010010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010010111011) (main:=2) ![(4619/1048576:ℚ), (321/262144:ℚ), (1:ℚ)] ![(2501/524288:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011101 :=
  adaptiveCornerCheck_split box_11000000001001001011101 false check_110000000010010010111010 check_110000000010010010111011

private theorem check_1100000000100100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101110 :=
  adaptiveCornerCheck_split box_1100000000100100101110 true check_11000000001001001011100 check_11000000001001001011101

private def box_1100000000100100101111 : RayRectangle := box_110000000010010010111.half false true

private theorem check_1100000000100100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100101111) (main:=2) ![(4727/1048576:ℚ), (609/524288:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010111 :=
  adaptiveCornerCheck_split box_110000000010010010111 false check_1100000000100100101110 check_1100000000100100101111

private theorem check_11000000001001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001011 :=
  adaptiveCornerCheck_split box_11000000001001001011 true check_110000000010010010110 check_110000000010010010111

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((17/512:ℚ):ℝ)≤x ∧ x≤((9/256:ℚ):ℝ)) (hy : ((7/512:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11000000001001001011.horizontal.Contains x := hx
  have hY : box_11000000001001001011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11000000001001001011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin2P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin2P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def box_1100000000100100100 : RayRectangle := ⟨⟨(1/32:ℚ),(9/256:ℚ)⟩,⟨(3/256:ℚ),(7/512:ℚ)⟩⟩

private def box_11000000001001001000 : RayRectangle := box_1100000000100100100.half false false

private def pw0 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (16707431/16777216:ℚ) (9934153575348,9934153575352) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (266393/16777216:ℚ) (14071489964,14071489968) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (594073/16777216:ℚ) (50166000485,50166000490) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15986535/16777216:ℚ) (9263399294610,9263399294617) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (16740453/16777216:ℚ) (9965291845057,9965291845061) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (266139/16777216:ℚ) (14050230670,14050230674) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561051/16777216:ℚ) (45818726426,45818726431) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (15986789/16777216:ℚ) (9263632570990,9263632570998) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (17/512:ℚ) (45302702149,45302702154) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16345/16384:ℚ) (9962298286193,9962298286196) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (231/16384:ℚ) (11655711471,11655711475) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (583/16384:ℚ) (50557242972,50557242977) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (15609/16384:ℚ) (9260718608687,9260718608695) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (16763321/16777216:ℚ) (9986876417049,9986876417052) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (243271/16777216:ℚ) (12185436803,12185436807) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (570951/16777216:ℚ) (47106753712,47106753717) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (15976889/16777216:ℚ) (9254541907330,9254541907338) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (17/512:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((17/512:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_11000000001001001000 : Fin 3 → ℚ := ![(-55351/16384:ℚ), (-64167/8192:ℚ), (-6972931/8388608:ℚ)]

private def mixed_11000000001001001000 : ℚ := (6981/32:ℚ)

private def form_11000000001001001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001000 mixed_11000000001001001000

private theorem check_11000000001001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001000) (cross:=mixed_11000000001001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001000) (ps:=profiles) box_11000000001001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_11000000001001001001 : RayRectangle := box_1100000000100100100.half false true

private def box_110000000010010010010 : RayRectangle := box_11000000001001001001.half true false

private def pw26 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (8376631/8388608:ℚ) (9977379838176,9977379838179) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (118473/8388608:ℚ) (11687122898,11687122902) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (290505/8388608:ℚ) (48428916369,48428916374) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (7991607/8388608:ℚ) (9260349451353,9260349451361) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw11,pw26,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (33520671/33554432:ℚ) (9984057495057,9984057495060) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (426977/33554432:ℚ) (9907146817,9907146821) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (1213409/33554432:ℚ) (51867094091,51867094096) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (31947807/33554432:ℚ) (9251801121892,9251801121899) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw31,pw1,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (33538413/33554432:ℚ) (9992434391709,9992434391712) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (442003/33554432:ℚ) (10465401671,10465401674) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1195667/33554432:ℚ) (50670239984,50670239989) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (31932781/33554432:ℚ) (9244905271007,9244905271015) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw31,pw26,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower (2-qHi) (2-qLo) (512/17:ℚ) (41092842742437,41092842743932) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (9/256:ℚ) pw40.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw22.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010010 : Fin 3 → ℚ := ![(-184007/32768:ℚ), (-128677/8192:ℚ), (-12628601/16777216:ℚ)]

private def mixed_110000000010010010010 : ℚ := (7111/16:ℚ)

private def form_110000000010010010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010010 mixed_110000000010010010010

private theorem check_110000000010010010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010010) (cross:=mixed_110000000010010010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010010) (ps:=profiles) box_110000000010010010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_110000000010010010011 : RayRectangle := box_11000000001001001001.half true true

private def box_1100000000100100100110 : RayRectangle := box_110000000010010010011.half false false

private def pw42 := cornerPower qLo qHi (35/1024:ℚ) (47432651404,47432651408) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (8380993/8388608:ℚ) (9985615867981,9985615867984) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (114111/8388608:ℚ) (11012491866,11012491869) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (294335/8388608:ℚ) (49444784461,49444784466) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (7987777/8388608:ℚ) (9253316297172,9253316297180) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw42,pw26,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (33541393/33554432:ℚ) (9993841654934,9993841654938) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (471791/33554432:ℚ) (11605104854,11605104857) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1159919/33554432:ℚ) (48290206805,48290206809) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31935761/33554432:ℚ) (9246272725342,9246272725350) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw42,pw6,![pw47,pw48,pw49,pw50]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (35/1024:ℚ) pw40.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((35/1024:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (1024/13:ℚ) (61243373168978,61243373171832) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (7/512:ℚ) pw51.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100100110 : Fin 3 → ℚ := ![(-36125/16384:ℚ), (-11929/2048:ℚ), (-3670617/4194304:ℚ)]

private def mixed_1100000000100100100110 : ℚ := (2697/16:ℚ)

private def form_1100000000100100100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100100110 mixed_1100000000100100100110

private theorem check_1100000000100100100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100100110) (cross:=mixed_1100000000100100100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100100110) (ps:=profiles) box_1100000000100100100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1100000000100100100111 : RayRectangle := box_110000000010010010011.half false true

private def box_11000000001001001001110 : RayRectangle := box_1100000000100100100111.half true false

private def pw52 := cornerPower qLo qHi (27/2048:ℚ) (10479102518,10479102521) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33532703/33554432:ℚ) (9989738128599,9989738128603) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (464097/33554432:ℚ) (11306573871,11306573874) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1168609/33554432:ℚ) (48864878480,48864878485) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31943455/33554432:ℚ) (9249803672381,9249803672388) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw42,pw52,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (16773611/16777216:ℚ) (9996594529919,9996594529922) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (224789/16777216:ℚ) (10751094064,10751094068) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (593429/16777216:ℚ) (50079834316,50079834321) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (15962603/16777216:ℚ) (9241429611553,9241429611561) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw31,pw52,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower (2-qHi) (2-qLo) (1024/35:ℚ) (40601420310122,40601420311586) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (35/1024:ℚ) (9/256:ℚ) pw61.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((35/1024:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(35/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (27/2048:ℚ) pw51.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001001110 : Fin 3 → ℚ := ![(3971/16384:ℚ), (2191/8192:ℚ), (-16085295/16777216:ℚ)]

private def mixed_11000000001001001001110 : ℚ := (-39/4:ℚ)

private def form_11000000001001001001110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001001110 mixed_11000000001001001001110

private theorem check_11000000001001001001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001001110) (cross:=mixed_11000000001001001001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001001110) (ps:=profiles) box_11000000001001001001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11000000001001001001111 : RayRectangle := box_1100000000100100100111.half true true

private def box_110000000010010010011110 : RayRectangle := box_11000000001001001001111.half false false

private def pw63 := cornerPower qLo qHi (71/2048:ℚ) (48511115356,48511115361) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (16769991/16777216:ℚ) (9993175320848,9993175320851) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (228409/16777216:ℚ) (11026797027,11026797030) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (588857/16777216:ℚ) (49469681605,49469681610) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15967175/16777216:ℚ) (9245625240176,9245625240184) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw63,pw52,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (4193589/4194304:ℚ) (9997298260487,9997298260490) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (58059/4194304:ℚ) (11321057425,11321057428) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (146123/4194304:ℚ) (48889733757,48889733762) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (3990837/4194304:ℚ) (9242113234513,9242113234521) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw63,pw6,![pw68,pw69,pw70,pw71]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (35/1024:ℚ) (71/2048:ℚ) pw61.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((35/1024:ℚ):ℝ) ((71/2048:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(35/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (2048/27:ℚ) (60291552280249,60291552283035) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (27/2048:ℚ) (7/512:ℚ) pw72.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((27/2048:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(27/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010011110 : Fin 3 → ℚ := ![(1993/8192:ℚ), (1151/4096:ℚ), (-16086927/16777216:ℚ)]

private def mixed_110000000010010010011110 : ℚ := (-10:ℚ)

private def form_110000000010010010011110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010011110 mixed_110000000010010010011110

private theorem check_110000000010010010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010011110) (cross:=mixed_110000000010010010011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010011110) (ps:=profiles) box_110000000010010010011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_110000000010010010011111 : RayRectangle := box_11000000001001001001111.half false true

private def box_1100000000100100100111110 : RayRectangle := box_110000000010010010011111.half true false

private def pw73 := cornerPower qLo qHi (55/4096:ℚ) (10788337983,10788337986) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1048261/1048576:ℚ) (9995239073572,9995239073575) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (14395/1048576:ℚ) (11173377484,11173377487) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (36667/1048576:ℚ) (49179060012,49179060017) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (997829/1048576:ℚ) (9243871470017,9243871470025) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw63,pw73,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (8387903/8388608:ℚ) (9998667989853,9998667989856) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (113345/8388608:ℚ) (10895554975,10895554979) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (295617/8388608:ℚ) (49786557792,49786557797) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7980351/8388608:ℚ) (9239685310560,9239685310568) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw31,pw73,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (2048/71:ℚ) (40363095653347,40363095654796) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (71/2048:ℚ) (9/256:ℚ) pw82.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((71/2048:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(71/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw83 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (27/2048:ℚ) (55/4096:ℚ) pw72.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((27/2048:ℚ):ℝ) ((55/4096:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(27/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100100111110 : Fin 3 → ℚ := ![(127/512:ℚ), (573/2048:ℚ), (-8044713/8388608:ℚ)]

private def mixed_1100000000100100100111110 : ℚ := (-10:ℚ)

private def form_1100000000100100100111110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100100111110 mixed_1100000000100100100111110

private theorem check_1100000000100100100111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100100111110) (cross:=mixed_1100000000100100100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100100111110) (ps:=profiles) box_1100000000100100100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1100000000100100100111111 : RayRectangle := box_110000000010010010011111.half true true

private def box_11000000001001001001111110 : RayRectangle := box_1100000000100100100111111.half false false

private def pw84 := cornerPower qLo qHi (143/4096:ℚ) (49053696439,49053696443) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33547987/33554432:ℚ) (9996955838967,9996955838970) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (457005/33554432:ℚ) (11033952177,11033952180) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1177901/33554432:ℚ) (49482131912,49482131917) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (31925971/33554432:ℚ) (9241780596849,9241780596857) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw84,pw73,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (8388089/8388608:ℚ) (9999019407447,9999019407450) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (115207/8388608:ℚ) (11180606039,11180606042) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (293383/8388608:ℚ) (49191549714,49191549719) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (7980537/8388608:ℚ) (9240026637120,9240026637128) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw84,pw6,![pw89,pw90,pw91,pw92]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (71/2048:ℚ) (143/4096:ℚ) pw82.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((71/2048:ℚ):ℝ) ((143/4096:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(71/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (4096/55:ℚ) (59834141039545,59834141042298) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (55/4096:ℚ) (7/512:ℚ) pw93.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((55/4096:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(55/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001001111110 : Fin 3 → ℚ := ![(239/1024:ℚ), (507/2048:ℚ), (-1005091/1048576:ℚ)]

private def mixed_11000000001001001001111110 : ℚ := (-9:ℚ)

private def form_11000000001001001001111110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001001111110 mixed_11000000001001001001111110

private theorem check_11000000001001001001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001001111110) (cross:=mixed_11000000001001001001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001001111110) (ps:=profiles) box_11000000001001001001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11000000001001001001111111 : RayRectangle := box_1100000000100100100111111.half false true

private def box_110000000010010010011111110 : RayRectangle := box_11000000001001001001111111.half true false

private def pw94 := cornerPower qLo qHi (111/8192:ℚ) (10944197249,10944197253) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (33550173/33554432:ℚ) (9997988312039,9997988312042) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (458915/33554432:ℚ) (11107132235,11107132239) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1175715/33554432:ℚ) (49336662092,49336662096) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (31924061/33554432:ℚ) (9240904289813,9240904289821) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw84,pw94,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (33553803/33554432:ℚ) (9999702889934,9999702889937) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (455285/33554432:ℚ) (10968204713,10968204717) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (1180277/33554432:ℚ) (49640424696,49640424701) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (31919499/33554432:ℚ) (9238811370623,9238811370631) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw31,pw94,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (4096/143:ℚ) (40245706918308,40245706919750) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (143/4096:ℚ) (9/256:ℚ) pw103.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((143/4096:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(143/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (55/4096:ℚ) (111/8192:ℚ) pw93.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((55/4096:ℚ):ℝ) ((111/8192:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(55/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010011111110 : Fin 3 → ℚ := ![(1021/4096:ℚ), (577/2048:ℚ), (-8045293/8388608:ℚ)]

private def mixed_110000000010010010011111110 : ℚ := (-10:ℚ)

private def form_110000000010010010011111110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010011111110 mixed_110000000010010010011111110

private theorem check_110000000010010010011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010011111110) (cross:=mixed_110000000010010010011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010011111110) (ps:=profiles) box_110000000010010010011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt14 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110000000010010010011111111 : RayRectangle := box_11000000001001001001111111.half true true

private def box_1100000000100100100111111110 : RayRectangle := box_110000000010010010011111111.half false false

private def pw105 := cornerPower qLo qHi (287/8192:ℚ) (49325821408,49325821412) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (33551989/33554432:ℚ) (9998846059758,9998846059761) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (457099/33554432:ℚ) (11037549530,11037549534) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1177995/33554432:ℚ) (49488390791,49488390796) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (31921781/33554432:ℚ) (9239858267120,9239858267128) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw105,pw94,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (33554175/33554432:ℚ) (9999878604872,9999878604875) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (459009/33554432:ℚ) (11110738375,11110738379) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (1175809/33554432:ℚ) (49342914174,49342914179) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (31919871/33554432:ℚ) (9238982027363,9238982027371) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw105,pw6,![pw110,pw111,pw112,pw113]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (143/4096:ℚ) (287/8192:ℚ) pw103.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((143/4096:ℚ):ℝ) ((287/8192:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(143/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (8192/111:ℚ) (59609824276082,59609824278818) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (111/8192:ℚ) (7/512:ℚ) pw114.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((111/8192:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(111/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100100111111110 : Fin 3 → ℚ := ![(565/2048:ℚ), (723/2048:ℚ), (-8053253/8388608:ℚ)]

private def mixed_1100000000100100100111111110 : ℚ := (-12:ℚ)

private def form_1100000000100100100111111110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100100111111110 mixed_1100000000100100100111111110

private theorem check_1100000000100100100111111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100100111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100100111111110) (cross:=mixed_1100000000100100100111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100100111111110) (ps:=profiles) box_1100000000100100100111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt16 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100000000100100100111111111 : RayRectangle := box_110000000010010010011111111.half false true

private def box_11000000001001001001111111110 : RayRectangle := box_1100000000100100100111111111.half true false

private def box_110000000010010010011111111100 : RayRectangle := box_11000000001001001001111111110.half false false

private def pw115 := cornerPower qLo qHi (223/16384:ℚ) (11022435904,11022435907) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (33553083/33554432:ℚ) (9999362799741,9999362799744) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (458053/33554432:ℚ) (11074083319,11074083322) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1176901/33554432:ℚ) (49415566176,49415566180) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (31920827/33554432:ℚ) (9239420602172,9239420602180) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw105,pw115,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (575/16384:ℚ) (49462092146,49462092151) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (65533/65536:ℚ) (9999274471458,9999274471461) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (891/65536:ℚ) (11002856960,11002856963) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2303/65536:ℚ) (49564386229,49564386234) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (62345/65536:ℚ) (9239334813399,9239334813407) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw120,pw94,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (16776995/16777216:ℚ) (9999791219613,9999791219616) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (228573/16777216:ℚ) (11039348370,11039348373) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (589021/16777216:ℚ) (49491520341,49491520345) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15959843/16777216:ℚ) (9238897157602,9238897157610) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw120,pw115,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (1/32768:ℚ) (696916,696919) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (8192/287:ℚ) (40187447226843,40187447228282) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (287/8192:ℚ) (575/16384:ℚ) pw130.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((287/8192:ℚ):ℝ) ((575/16384:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(287/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (111/8192:ℚ) (223/16384:ℚ) pw114.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((111/8192:ℚ):ℝ) ((223/16384:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(111/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010011111111100 : Fin 3 → ℚ := ![(117/1024:ℚ), (-35/512:ℚ), (-16011287/16777216:ℚ)]

private def mixed_110000000010010010011111111100 : ℚ := (0:ℚ)

private def form_110000000010010010011111111100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010011111111100 mixed_110000000010010010011111111100

private theorem check_110000000010010010011111111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010011111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010011111111100) (cross:=mixed_110000000010010010011111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010011111111100) (ps:=profiles) box_110000000010010010011111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110000000010010010011111111101 : RayRectangle := box_11000000001001001001111111110.half false true

private theorem check_110000000010010010011111111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010011111111101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010010011111111101) (main:=2) ![⟨(49530279535,49530279540),
    (1409368552604,1409368552657),
    (1410801822968,1410801823021)⟩,⟨(10983290865,10983290869),
    (807701476396,807701476436),
    (809827757279,809827757319)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9239099927995,9239099928003),
    (9711775433527,9711775433535),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001001111111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001001111111110 :=
  adaptiveCornerCheck_split box_11000000001001001001111111110 false check_110000000010010010011111111100 check_110000000010010010011111111101

private def box_11000000001001001001111111111 : RayRectangle := box_1100000000100100100111111111.half true true

private theorem check_11000000001001001001111111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001001111111111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001001111111111) (main:=2) ![⟨(49462092146,49462092151),
    (1407934247326,1407934247379),
    (1410801822968,1410801823021)⟩,⟨(11061632318,11061632322),
    (809827757279,809827757319),
    (811950084490,811950084530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238630163799,9238630163806),
    (9711410909941,9711410909949),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100100111111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100100111111111 :=
  adaptiveCornerCheck_split box_1100000000100100100111111111 true check_11000000001001001001111111110 check_11000000001001001001111111111

private theorem check_110000000010010010011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010011111111 :=
  adaptiveCornerCheck_split box_110000000010010010011111111 false check_1100000000100100100111111110 check_1100000000100100100111111111

private theorem check_11000000001001001001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001001111111 :=
  adaptiveCornerCheck_split box_11000000001001001001111111 true check_110000000010010010011111110 check_110000000010010010011111111

private theorem check_1100000000100100100111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100100111111 :=
  adaptiveCornerCheck_split box_1100000000100100100111111 false check_11000000001001001001111110 check_11000000001001001001111111

private theorem check_110000000010010010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010011111 :=
  adaptiveCornerCheck_split box_110000000010010010011111 true check_1100000000100100100111110 check_1100000000100100100111111

private theorem check_11000000001001001001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001001111 :=
  adaptiveCornerCheck_split box_11000000001001001001111 false check_110000000010010010011110 check_110000000010010010011111

private theorem check_1100000000100100100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100100111 :=
  adaptiveCornerCheck_split box_1100000000100100100111 true check_11000000001001001001110 check_11000000001001001001111

private theorem check_110000000010010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010011 :=
  adaptiveCornerCheck_split box_110000000010010010011 false check_1100000000100100100110 check_1100000000100100100111

private theorem check_11000000001001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001001 :=
  adaptiveCornerCheck_split box_11000000001001001001 true check_110000000010010010010 check_110000000010010010011

private theorem check_1100000000100100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100100 :=
  adaptiveCornerCheck_split box_1100000000100100100 false check_11000000001001001000 check_11000000001001001001

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/32:ℚ):ℝ)≤x ∧ x≤((9/256:ℚ):ℝ)) (hy : ((3/256:ℚ):ℝ)≤y ∧ y≤((7/512:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_1100000000100100100.horizontal.Contains x := hx
  have hY : box_1100000000100100100.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1100000000100100100 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin2P1
end

open HlawkaSchatten.Threshold

private theorem HlawkaHighG1RationalPack480Bin2Verified (x y : ℝ) (hr : ((((17/512:ℚ):ℝ)≤x ∧ x≤((9/256:ℚ):ℝ)) ∧ (((7/512:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((9/256:ℚ):ℝ)) ∧ (((3/256:ℚ):ℝ)≤y ∧ y≤((7/512:ℚ):ℝ)))) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (HlawkaHighG1RationalPack480Bin2P0.weights j i:ℝ))
      (fun k => (HlawkaHighG1RationalPack480Bin2P0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  rcases hr with hr | hr
  · exact HlawkaHighG1RationalPack480Bin2P0.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin2P1.verified x y hr.1 hr.2

theorem solution :
    ∀ x y : ℝ,
      (((((17/512:ℚ):ℝ)≤x ∧ x≤((9/256:ℚ):ℝ)) ∧ (((7/512:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((9/256:ℚ):ℝ)) ∧ (((3/256:ℚ):ℝ)≤y ∧ y≤((7/512:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  obtain ⟨h,H⟩ := HlawkaHighG1RationalPack480Bin2Verified x y hr
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj

#print axioms solution
