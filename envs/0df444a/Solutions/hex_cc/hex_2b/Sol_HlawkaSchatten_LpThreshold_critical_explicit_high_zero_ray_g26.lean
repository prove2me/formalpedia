-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:16:39.958142+00:00
-- url     : https://prove2.me/submissions/15c5e6aa-d9a5-42e1-b620-6bc7a3affb40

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

namespace HlawkaExplicitHighZeroBox10101001Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)],![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)],![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)],![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)],![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)]⟩,
  ⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩,
  ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def pw1 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (7494369/16777216:ℚ) (2787964113398,2787964113425) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15882977/16777216:ℚ) (9168471294017,9168471294025) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17671455/16777216:ℚ) (10857872290405,10857872290414) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (348057/524288:ℚ) (5224012325567,5224012325592) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (438375/524288:ℚ) (7530263176804,7530263176822) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (610201/524288:ℚ) (12719023788482,12719023788505) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (7056191/33554432:ℚ) (844686951489,844686951506) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (23833407/33554432:ℚ) (5814762862199,5814762862223) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26498241/33554432:ℚ) (6878429400643,6878429400664) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(693837/8388608:ℚ), (919179/16777216:ℚ), (-6593073/8388608:ℚ)]

private def mixed_0000 : ℚ := (14861/262144:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (3730925/16777216:ℚ) (922938219297,922938219314) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (16313837/16777216:ℚ) (9565790590102,9565790590108) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17240595/16777216:ℚ) (10441282287437,10441282287443) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (10832231/33554432:ℚ) (1666221473157,1666221473180) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (27609447/33554432:ℚ) (7341183249767,7341183249785) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (31110809/33554432:ℚ) (8870581103408,8870581103418) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (19220839/33554432:ℚ) (4134991833602,4134991833629) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1758683/16777216:ℚ) (280206359773,280206359782) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (14341595/16777216:ℚ) (7798812591039,7798812591055) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (15018533/16777216:ℚ) (8390259181414,8390259181427) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (5952987/16777216:ℚ) (1935489010041,1935489010065) (by decide +kernel)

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

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_000100 : Fin 3 → ℚ := ![(461843/4194304:ℚ), (891167/8388608:ℚ), (-621123/1048576:ℚ)]

private def mixed_000100 : ℚ := (212023/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 1 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half false false

private def box_00010100 : RayRectangle := box_0001010.half true false

private def pw38 := cornerPower qLo qHi (477709/4194304:ℚ) (319590203129,319590203140) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (4147725/4194304:ℚ) (9824557769449,9824557769453) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4240883/4194304:ℚ) (10176585662044,10176585662048) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (43875/262144:ℚ) (588243972008,588243972022) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (240483/262144:ℚ) (8722367326409,8722367326420) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (251037/262144:ℚ) (9336825469820,9336825469827) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (76643/262144:ℚ) (1424043174876,1424043174898) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (1024981/16777216:ℚ) (119082805011,119082805017) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (15705045/16777216:ℚ) (9006211650353,9006211650363) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (15752235/16777216:ℚ) (9049140898374,9049140898383) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (3122133/16777216:ℚ) (695907982182,695907982198) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw41,pw31,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw51.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw52.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_00010100 : Fin 3 → ℚ := ![(199791/1048576:ℚ), (1689075/8388608:ℚ), (-474953/1048576:ℚ)]

private def mixed_00010100 : ℚ := (18535/65536:ℚ)

private def form_00010100 : CornerBilinear := cornerBilinearOf 1 shift_00010100 mixed_00010100

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100) (cross:=mixed_00010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100) (ps:=profiles) box_00010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw35,pw53,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00010101 : RayRectangle := box_0001010.half true true

private def box_000101010 : RayRectangle := box_00010101.half true false

private def box_0001010100 : RayRectangle := box_000101010.half false false

private def box_00010101000 : RayRectangle := box_0001010100.half false false

private def box_000101010000 : RayRectangle := box_00010101000.half true false

private def pw55 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (1469007/16777216:ℚ) (210664547204,210664547213) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (16673359/16777216:ℚ) (9902062917546,9902062917549) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16881073/16777216:ℚ) (10098292369672,10098292369676) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw56,pw57,pw58,pw56]⟩

private def pw59 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1686765/16777216:ℚ) (262263520957,262263520966) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (16366829/16777216:ℚ) (9615085976922,9615085976928) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16663315/16777216:ℚ) (9892610307451,9892610307454) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (2211053/16777216:ℚ) (402755635800,402755635811) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw31,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1248649/16777216:ℚ) (162824317674,162824317681) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (16453001/16777216:ℚ) (9695446281204,9695446281209) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16577143/16777216:ℚ) (9811649130828,9811649130832) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1772937/16777216:ℚ) (283814416143,283814416153) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw59,pw55,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw69.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_000101010000 : Fin 3 → ℚ := ![(52925/262144:ℚ), (28705/131072:ℚ), (-60869/262144:ℚ)]

private def mixed_000101010000 : ℚ := (3713/8192:ℚ)

private def form_000101010000 : CornerBilinear := cornerBilinearOf 1 shift_000101010000 mixed_000101010000

private theorem check_000101010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101010000) (cross:=mixed_000101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101010000) (ps:=profiles) box_000101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw35,pw53,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_000101010001 : RayRectangle := box_00010101000.half true true

private def box_0001010100010 : RayRectangle := box_000101010001.half false false

private theorem check_0001010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100010 :=
  adaptiveCornerCheck_omitted (r:=box_0001010100010) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(204512365231,204512365239),
    (2740331535159,2740331535227),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010100011 : RayRectangle := box_000101010001.half false true

private def pw71 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (339643/4194304:ℚ) (186121230880,186121230888) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (4140731/4194304:ℚ) (9798313566740,9798313566744) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (4182341/4194304:ℚ) (9954831403093,9954831403097) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (405179/4194304:ℚ) (246174177024,246174177033) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw71,pw55,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (1857059/33554432:ℚ) (101817468023,101817468029) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33314339/33554432:ℚ) (9886828297159,9886828297163) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (33270237/33554432:ℚ) (9866091826126,9866091826130) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (2381347/33554432:ℚ) (151005741163,151005741170) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw71,pw50,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (821641/16777216:ℚ) (83876291981,83876291987) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (16550281/16777216:ℚ) (9786461707841,9786461707846) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (16479863/16777216:ℚ) (9720547066245,9720547066250) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1345929/16777216:ℚ) (183383459651,183383459659) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw59,pw50,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw85.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010100011 : Fin 3 → ℚ := ![(60505/262144:ℚ), (131589/524288:ℚ), (23275/262144:ℚ)]

private def mixed_0001010100011 : ℚ := (6069/8192:ℚ)

private def form_0001010100011 : CornerBilinear := cornerBilinearOf 1 shift_0001010100011 mixed_0001010100011

private theorem check_0001010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010100011) (cross:=mixed_0001010100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010100011) (ps:=profiles) box_0001010100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw35,pw52] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_000101010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010001 :=
  adaptiveCornerCheck_split box_000101010001 false check_0001010100010 check_0001010100011

private theorem check_00010101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101000 :=
  adaptiveCornerCheck_split box_00010101000 true check_000101010000 check_000101010001

private def box_00010101001 : RayRectangle := box_0001010100.half false true

private def pw86 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1464187/16777216:ℚ) (209570045479,209570045488) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16144251/16777216:ℚ) (9408664109535,9408664109542) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16361605/16777216:ℚ) (9610222238167,9610222238173) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (2512763/16777216:ℚ) (493276082566,493276082579) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw86,pw31,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (305545/8388608:ℚ) (52462576720,52462576725) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8169865/8388608:ℚ) (9589865664106,9589865664112) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (8083063/8388608:ℚ) (9428877965315,9428877965322) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (829833/8388608:ℚ) (255616830383,255616830392) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw86,pw50,![pw91,pw92,pw93,pw94]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw85.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010101001 : Fin 3 → ℚ := ![(15905/65536:ℚ), (2190881/8388608:ℚ), (32001/524288:ℚ)]

private def mixed_00010101001 : ℚ := (12027/16384:ℚ)

private def form_00010101001 : CornerBilinear := cornerBilinearOf 1 shift_00010101001 mixed_00010101001

private theorem check_00010101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101001) (cross:=mixed_00010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101001) (ps:=profiles) box_00010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw35,pw35,pw70] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_split box_0001010100 false check_00010101000 check_00010101001

private def box_0001010101 : RayRectangle := box_000101010.half false true

private def pw96 := cornerPower qLo qHi (423905/33554432:ℚ) (9794409280,9794409283) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (31881185/33554432:ℚ) (9221240875548,9221240875556) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (31033375/33554432:ℚ) (8835612758997,8835612759008) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (4618209/33554432:ℚ) (431429014129,431429014141) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw41,pw50,![pw96,pw97,pw98,pw99]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw51.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_0001010101 : Fin 3 → ℚ := ![(165219/524288:ℚ), (1380283/4194304:ℚ), (544437/1048576:ℚ)]

private def mixed_0001010101 : ℚ := (80137/65536:ℚ)

private def form_0001010101 : CornerBilinear := cornerBilinearOf 1 shift_0001010101 mixed_0001010101

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010101) (cross:=mixed_0001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010101) (ps:=profiles) box_0001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt9 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw35,pw100] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 false check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half true true

private def box_0001010110 : RayRectangle := box_000101011.half false false

private def box_00010101100 : RayRectangle := box_0001010110.half true false

private def box_000101011000 : RayRectangle := box_00010101100.half false false

private def box_0001010110000 : RayRectangle := box_000101011000.half false false

private theorem check_0001010110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010110000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(99907920551,99907920557),
    (2250731490695,2250731490759),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010110001 : RayRectangle := box_000101011000.half false true

private def box_00010101100010 : RayRectangle := box_0001010110001.half true false

private theorem check_00010101100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101100010 :=
  adaptiveCornerCheck_omitted (r:=box_00010101100010) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1975308641971,1975308642033),
    (1669361864012,1669361864069)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010101100011 : RayRectangle := box_0001010110001.half true true

private theorem check_00010101100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101100011 :=
  adaptiveCornerCheck_omitted (r:=box_00010101100011) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(58612799235,58612799240),
    (1669361864012,1669361864069),
    (1316872427980,1316872428031)⟩,⟨(123456790122,123456790128),
    (2250731490695,2250731490759),
    (1669361864012,1669361864069)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110001 :=
  adaptiveCornerCheck_split box_0001010110001 true check_00010101100010 check_00010101100011

private theorem check_000101011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011000 :=
  adaptiveCornerCheck_split box_000101011000 false check_0001010110000 check_0001010110001

private def box_000101011001 : RayRectangle := box_00010101100.half false true

private def pw101 := cornerPower qLo qHi (826787/33554432:ℚ) (28236811355,28236811359) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (33332643/33554432:ℚ) (9895439435563,9895439435566) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32727645/33554432:ℚ) (9612286702395,9612286702401) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1875363/33554432:ℚ) (103412649461,103412649467) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw59,pw95,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (438035/33554432:ℚ) (10316884014,10316884017) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (32943891/33554432:ℚ) (9713146190047,9713146190052) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (32067821/33554432:ℚ) (9306946967353,9306946967360) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (2535187/33554432:ℚ) (166757100417,166757100425) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw86,pw95,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw109.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101011001 : Fin 3 → ℚ := ![(83943/262144:ℚ), (2869523/8388608:ℚ), (710643/524288:ℚ)]

private def mixed_000101011001 : ℚ := (16175/8192:ℚ)

private def form_000101011001 : CornerBilinear := cornerBilinearOf 1 shift_000101011001 mixed_000101011001

private theorem check_000101011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011001) (cross:=mixed_000101011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011001) (ps:=profiles) box_000101011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw35,pw52] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00010101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101100 :=
  adaptiveCornerCheck_split box_00010101100 false check_000101011000 check_000101011001

private def box_00010101101 : RayRectangle := box_0001010110.half true true

private def box_000101011010 : RayRectangle := box_00010101101.half false false

private def box_0001010110100 : RayRectangle := box_000101011010.half true false

private theorem check_0001010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010110100) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(58612799235,58612799240),
    (1975308641971,1975308642033),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010110101 : RayRectangle := box_000101011010.half true true

private theorem check_0001010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110101 :=
  adaptiveCornerCheck_omitted (r:=box_0001010110101) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011010 :=
  adaptiveCornerCheck_split box_000101011010 true check_0001010110100 check_0001010110101

private def box_000101011011 : RayRectangle := box_00010101101.half false true

private def box_0001010110110 : RayRectangle := box_000101011011.half true false

private def pw110 := cornerPower qLo qHi (445101/33554432:ℚ) (10581899980,10581899984) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (33475245/33554432:ℚ) (9962621400974,9962621400978) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (32585043/33554432:ℚ) (9545988399441,9545988399447) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1493677/33554432:ℚ) (72099783611,72099783617) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw59,pw68,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (12481/4194304:ℚ) (990225399,990225402) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (4141249/4194304:ℚ) (9800256415332,9800256415336) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (3985215/4194304:ℚ) (9221486137294,9221486137302) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (274625/4194304:ℚ) (132901982134,132901982140) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw86,pw68,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw118.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010110110 : Fin 3 → ℚ := ![(111267/262144:ℚ), (7486257/16777216:ℚ), (1228927/262144:ℚ)]

private def mixed_0001010110110 : ℚ := (43499/8192:ℚ)

private def form_0001010110110 : CornerBilinear := cornerBilinearOf 1 shift_0001010110110 mixed_0001010110110

private theorem check_0001010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010110110) (cross:=mixed_0001010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010110110) (ps:=profiles) box_0001010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw35,pw69] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0001010110111 : RayRectangle := box_000101011011.half true true

private def box_00010101101110 : RayRectangle := box_0001010110111.half false false

private def box_000101011011100 : RayRectangle := box_00010101101110.half true false

private def box_0001010110111000 : RayRectangle := box_000101011011100.half false false

private theorem check_0001010110111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110111000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010110111000) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (877914951986,877914952028),
    (585276634656,585276634690)⟩,⟨(78251337374,78251337380),
    (1826887690105,1826887690165),
    (1500487660462,1500487660517)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010110111001 : RayRectangle := box_000101011011100.half false true

private def pw119 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (352907/33554432:ℚ) (7324907269,7324907272) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (33383051/33554432:ℚ) (9919168237038,9919168237041) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (32415093/33554432:ℚ) (9467196915525,9467196915531) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1663627/33554432:ℚ) (85528143217,85528143223) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw119,pw68,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (182121/33554432:ℚ) (2567095431,2567095434) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (33474409/33554432:ℚ) (9962227059951,9962227059954) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32323735/33554432:ℚ) (9424941592394,9424941592401) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1492841/33554432:ℚ) (72035834954,72035834959) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw119,pw84,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (263757/33554432:ℚ) (4617146682,4617146685) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33293901/33554432:ℚ) (9877216485847,9877216485851) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32242099/33554432:ℚ) (9387241987249,9387241987256) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1836621/33554432:ℚ) (100047148666,100047148673) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw128,pw68,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (103017/33554432:ℚ) (1040498012,1040498016) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (33395305/33554432:ℚ) (9924939790457,9924939790460) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (32140695/33554432:ℚ) (9340491199968,9340491199975) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1675881/33554432:ℚ) (86528796504,86528796509) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw128,pw84,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw138.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw139.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010110111001 : Fin 3 → ℚ := ![(31007/65536:ℚ), (8294417/16777216:ℚ), (149493/16384:ℚ)]

private def mixed_0001010110111001 : ℚ := (5023/512:ℚ)

private def form_0001010110111001 : CornerBilinear := cornerBilinearOf 1 shift_0001010110111001 mixed_0001010110111001

private theorem check_0001010110111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010110111001) (cross:=mixed_0001010110111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010110111001) (ps:=profiles) box_0001010110111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_000101011011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011011100 :=
  adaptiveCornerCheck_split box_000101011011100 false check_0001010110111000 check_0001010110111001

private def box_000101011011101 : RayRectangle := box_00010101101110.half true true

private theorem check_000101011011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011011101 :=
  adaptiveCornerCheck_omitted (r:=box_000101011011101) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(68170788409,68170788415),
    (1826887690105,1826887690165),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101101110 :=
  adaptiveCornerCheck_split box_00010101101110 true check_000101011011100 check_000101011011101

private def box_00010101101111 : RayRectangle := box_0001010110111.half false true

private def box_000101011011110 : RayRectangle := box_00010101101111.half true false

private def pw140 := cornerPower qLo qHi (1149/8388608:ℚ) (7528415,7528418) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (8321923/8388608:ℚ) (9874297131244,9874297131248) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (7931005/8388608:ℚ) (9149295534960,9149295534969) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (523139/8388608:ℚ) (123028236141,123028236148) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw86,pw84,![pw140,pw141,pw142,pw143]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101011011110 : Fin 3 → ℚ := ![(210827/262144:ℚ), (3397289/4194304:ℚ), (851097/32768:ℚ)]

private def mixed_000101011011110 : ℚ := (7037/256:ℚ)

private def form_000101011011110 : CornerBilinear := cornerBilinearOf 1 shift_000101011011110 mixed_000101011011110

private theorem check_000101011011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011011110) (cross:=mixed_000101011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011011110) (ps:=profiles) box_000101011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt22 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw69] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_000101011011111 : RayRectangle := box_00010101101111.half true true

private def box_0001010110111110 : RayRectangle := box_000101011011111.half true false

private def pw144 := cornerPower qLo qHi (8941/8388608:ℚ) (194540454,194540457) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (8364781/8388608:ℚ) (9955018144301,9955018144305) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8019219/8388608:ℚ) (9311112601256,9311112601263) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (402157/8388608:ℚ) (81090141481,81090141486) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw128,pw137,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (58767/33554432:ℚ) (427431399,427431402) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33364593/33554432:ℚ) (9910476979490,9910476979494) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (31647119/33554432:ℚ) (9114168435073,9114168435082) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (2038385/33554432:ℚ) (118018662576,118018662582) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw86,pw137,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw153 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw153.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010110111110 : Fin 3 → ℚ := ![(180695/262144:ℚ), (5888669/8388608:ℚ), (796285/65536:ℚ)]

private def mixed_0001010110111110 : ℚ := (6541/512:ℚ)

private def form_0001010110111110 : CornerBilinear := cornerBilinearOf 1 shift_0001010110111110 mixed_0001010110111110

private theorem check_0001010110111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010110111110) (cross:=mixed_0001010110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010110111110) (ps:=profiles) box_0001010110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0001010110111111 : RayRectangle := box_000101011011111.half true true

private def box_00010101101111110 : RayRectangle := box_0001010110111111.half false false

private def box_000101011011111100 : RayRectangle := box_00010101101111110.half true false

private def pw154 := cornerPower qLo qHi (4897/16777216:ℚ) (24974149,24974152) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (16749345/16777216:ℚ) (9973682748472,9973682748475) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16018655/16777216:ℚ) (9292915847548,9292915847555) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (791329/16777216:ℚ) (79025031400,79025031406) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw128,pw152,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (3813/33554432:ℚ) (5599408,5599411) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33419547/33554432:ℚ) (9936361262821,9936361262824) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (31854309/33554432:ℚ) (9208923124326,9208923124334) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1831195/33554432:ℚ) (99579081297,99579081303) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw158,pw137,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (26723/33554432:ℚ) (122578889,122578892) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33462173/33554432:ℚ) (9956456000587,9956456000590) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31811683/33554432:ℚ) (9189399331532,9189399331540) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1808285/33554432:ℚ) (97611726288,97611726294) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw158,pw152,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-121/128:ℚ) pw167.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-121/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/256:ℚ) (-1/512:ℚ) pw169.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((-1/512:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101011011111100 : Fin 3 → ℚ := ![(97615/131072:ℚ), (6339643/8388608:ℚ), (190059/16384:ℚ)]

private def mixed_000101011011111100 : ℚ := (765/64:ℚ)

private def form_000101011011111100 : CornerBilinear := cornerBilinearOf 1 shift_000101011011111100 mixed_000101011011111100

private theorem check_000101011011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011011111100) (cross:=mixed_000101011011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011011111100) (ps:=profiles) box_000101011011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_000101011011111101 : RayRectangle := box_00010101101111110.half true true

private def box_0001010110111111010 : RayRectangle := box_000101011011111101.half false false

private theorem check_0001010110111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110111111010 :=
  adaptiveCornerCheck_omitted (r:=box_0001010110111111010) (main:=1) ![⟨(9237220924104,9237220924112),
    (9723070854223,9723070854231),
    (9699741024425,9699741024433)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(169350877,169350880),
    (260122948735,260122948755),
    (0,0)⟩,⟨(86143427828,86143427834),
    (1788433496594,1788433496653),
    (1669361864012,1669361864069)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010110111111011 : RayRectangle := box_000101011011111101.half false true

private def pw170 := cornerPower qLo qHi (243/256:ℚ) (9207176050528,9207176050536) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (215/2097152:ℚ) (4756429,4756432) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (2092841/2097152:ℚ) (9967438392394,9967438392397) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1994967/2097152:ℚ) (9238798984292,9238798984300) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (106281/2097152:ℚ) (88551788918,88551788924) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw170,pw152,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (13029/16777216:ℚ) (117779483,117779486) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16764187/16777216:ℚ) (9987694152940,9987694152943) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (15938277/16777216:ℚ) (9219117972151,9219117972159) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (838939/16777216:ℚ) (86692276964,86692276970) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw170,pw175,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (57149/33554432:ℚ) (408929963,408929966) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (33497283/33554432:ℚ) (9973018798313,9973018798316) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (31776573/33554432:ℚ) (9173329546681,9173329546690) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1777859/33554432:ℚ) (95021418416,95021418422) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw158,pw175,![pw180,pw181,pw182,pw183]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-243/256:ℚ) (-121/128:ℚ) pw167.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-243/256:ℚ):ℝ) ((-121/128:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/512:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010110111111011 : Fin 3 → ℚ := ![(34445/65536:ℚ), (9196045/16777216:ℚ), (-943597/16384:ℚ)]

private def mixed_0001010110111111011 : ℚ := (-61:ℚ)

private def form_0001010110111111011 : CornerBilinear := cornerBilinearOf 1 shift_0001010110111111011 mixed_0001010110111111011

private theorem check_0001010110111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010110111111011) (cross:=mixed_0001010110111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010110111111011) (ps:=profiles) box_0001010110111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_000101011011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011011111101 :=
  adaptiveCornerCheck_split box_000101011011111101 false check_0001010110111111010 check_0001010110111111011

private theorem check_00010101101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101101111110 :=
  adaptiveCornerCheck_split box_00010101101111110 true check_000101011011111100 check_000101011011111101

private def box_00010101101111111 : RayRectangle := box_0001010110111111.half false true

private def pw184 := cornerPower qLo qHi (65343/16777216:ℚ) (1517049827,1517049830) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16711873/16777216:ℚ) (9938340088965,9938340088969) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (15793983/16777216:ℚ) (9087182275358,9087182275367) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (983233/16777216:ℚ) (111487360551,111487360557) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw86,pw175,![pw184,pw185,pw186,pw187]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw152.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw152 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010101101111111 : Fin 3 → ℚ := ![(57535/131072:ℚ), (3911045/8388608:ℚ), (-2236343/65536:ℚ)]

private def mixed_00010101101111111 : ℚ := (-18583/512:ℚ)

private def form_00010101101111111 : CornerBilinear := cornerBilinearOf 1 shift_00010101101111111 mixed_00010101101111111

private theorem check_00010101101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101101111111) (cross:=mixed_00010101101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101101111111) (ps:=profiles) box_00010101101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt35 pt29 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0001010110111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110111111 :=
  adaptiveCornerCheck_split box_0001010110111111 false check_00010101101111110 check_00010101101111111

private theorem check_000101011011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011011111 :=
  adaptiveCornerCheck_split box_000101011011111 true check_0001010110111110 check_0001010110111111

private theorem check_00010101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101101111 :=
  adaptiveCornerCheck_split box_00010101101111 true check_000101011011110 check_000101011011111

private theorem check_0001010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110111 :=
  adaptiveCornerCheck_split box_0001010110111 false check_00010101101110 check_00010101101111

private theorem check_000101011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011011 :=
  adaptiveCornerCheck_split box_000101011011 true check_0001010110110 check_0001010110111

private theorem check_00010101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101101 :=
  adaptiveCornerCheck_split box_00010101101 false check_000101011010 check_000101011011

private theorem check_0001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110 :=
  adaptiveCornerCheck_split box_0001010110 true check_00010101100 check_00010101101

private def box_0001010111 : RayRectangle := box_000101011.half false true

private def box_00010101110 : RayRectangle := box_0001010111.half true false

private def pw188 := cornerPower qLo qHi (146517/33554432:ℚ) (1818475368,1818475371) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (32359339/33554432:ℚ) (9441401022098,9441401022104) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (30555221/33554432:ℚ) (8620815529432,8620815529444) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (4047787/33554432:ℚ) (350074795170,350074795181) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw41,pw95,![pw188,pw189,pw190,pw191]⟩

private def shift_00010101110 : Fin 3 → ℚ := ![(677747/1048576:ℚ), (10868671/16777216:ℚ), (736497/131072:ℚ)]

private def mixed_00010101110 : ℚ := (213723/32768:ℚ)

private def form_00010101110 : CornerBilinear := cornerBilinearOf 1 shift_00010101110 mixed_00010101110

private theorem check_00010101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101110) (cross:=mixed_00010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101110) (ps:=profiles) box_00010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt18 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw16,pw70] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_00010101111 : RayRectangle := box_0001010111.half true true

private def pw192 := cornerPower qLo qHi (6907/262144:ℚ) (31401271379,31401271384) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (255237/262144:ℚ) (9585622337574,9585622337579) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (236283/262144:ℚ) (8482158628749,8482158628761) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (25861/262144:ℚ) (254504090656,254504090666) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw41,pw175,![pw192,pw193,pw194,pw195]⟩

private def gap24Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010101111 : Fin 3 → ℚ := ![(147583/524288:ℚ), (1336345/4194304:ℚ), (-2577303/524288:ℚ)]

private def mixed_00010101111 : ℚ := (-84429/16384:ℚ)

private def form_00010101111 : CornerBilinear := cornerBilinearOf 1 shift_00010101111 mixed_00010101111

private theorem check_00010101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101111) (cross:=mixed_00010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101111) (ps:=profiles) box_00010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw52] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010111 :=
  adaptiveCornerCheck_split box_0001010111 true check_00010101110 check_00010101111

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_split box_000101011 false check_0001010110 check_0001010111

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 true check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 true check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half false true

private def box_00010110 : RayRectangle := box_0001011.half true false

private def pw196 := cornerPower qLo qHi (216759/33554432:ℚ) (3382924470,3382924473) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (29576887/33554432:ℚ) (8187439975935,8187439975949) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (29143369/33554432:ℚ) (7998052104836,7998052104851) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (8605367/33554432:ℚ) (1156959288280,1156959288300) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw196,pw197,pw198,pw199]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw200 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_00010110 : Fin 3 → ℚ := ![(132345/524288:ℚ), (267921/1048576:ℚ), (389131/2097152:ℚ)]

private def mixed_00010110 : ℚ := (265431/262144:ℚ)

private def form_00010110 : CornerBilinear := cornerBilinearOf 1 shift_00010110 mixed_00010110

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110) (cross:=mixed_00010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110) (ps:=profiles) box_00010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw15,pw16,pw200] (by decide +kernel) (gx:=gap25Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00010111 : RayRectangle := box_0001011.half true true

private def pw201 := cornerPower qLo qHi (2629545/33554432:ℚ) (176700856181,176700856189) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (30924887/33554432:ℚ) (8786706565351,8786706565362) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (27795369/33554432:ℚ) (7419690880139,7419690880156) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (5759063/33554432:ℚ) (612171029803,612171029818) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw22,pw175,![pw201,pw202,pw203,pw204]⟩

private def gap26Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_00010111 : Fin 3 → ℚ := ![(351703/2097152:ℚ), (3674977/16777216:ℚ), (-55657/524288:ℚ)]

private def mixed_00010111 : ℚ := (43877/131072:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 1 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw16,pw205] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 true check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 false check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw206 := cornerPower qLo qHi (1663779/8388608:ℚ) (769864761989,769864762006) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (6724829/8388608:ℚ) (7044170876117,7044170876136) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (5858083/8388608:ℚ) (5660435626912,5660435626937) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (2530525/8388608:ℚ) (1496441961699,1496441961721) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw175,![pw206,pw207,pw208,pw209]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw210 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw211 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_00011 : Fin 3 → ℚ := ![(168733/4194304:ℚ), (1035479/8388608:ℚ), (-5821761/8388608:ℚ)]

private def mixed_00011 : ℚ := (-249531/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 1 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt40 pt3 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw15,pw15,pw211] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private def box_001000000000 : RayRectangle := box_00100000000.half true false

private def box_0010000000000 : RayRectangle := box_001000000000.half false false

private theorem check_0010000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(4572473707,4572473710),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000001 : RayRectangle := box_001000000000.half false true

private def box_00100000000010 : RayRectangle := box_0010000000001.half true false

private def box_001000000000100 : RayRectangle := box_00100000000010.half false false

private theorem check_001000000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000100) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(49598501587,49598501592),
    (1669361864012,1669361864069),
    (1112907909340,1112907909388)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000000101 : RayRectangle := box_00100000000010.half false true

private def box_0010000000001010 : RayRectangle := box_001000000000101.half true false

private def box_00100000000010100 : RayRectangle := box_0010000000001010.half false false

private def box_001000000000101000 : RayRectangle := box_00100000000010100.half true false

private def box_0010000000001010000 : RayRectangle := box_001000000000101000.half false false

private theorem check_0010000000001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001010000) (main:=1) ![⟨(9237220924104,9237220924112),
    (9723070854223,9723070854231),
    (9699741024425,9699741024433)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(169350877,169350880),
    (0,0),
    (260122948735,260122948755)⟩,⟨(80850899971,80850899976),
    (1749383462102,1749383462160),
    (1628314869340,1628314869397)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000001010001 : RayRectangle := box_001000000000101000.half false true

private theorem check_0010000000001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001010001) (main:=1) ![⟨(9177167318023,9177167318031),
    (9699741024425,9699741024433),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(169350877,169350880),
    (0,0),
    (260122948735,260122948755)⟩,⟨(91558790509,91558790514),
    (1826887690105,1826887690165),
    (1709704882084,1709704882143)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101000 :=
  adaptiveCornerCheck_split box_001000000000101000 false check_0010000000001010000 check_0010000000001010001

private def box_001000000000101001 : RayRectangle := box_00100000000010100.half true true

private theorem check_001000000000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101001 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000101001) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(966065892,966065895),
    (260122948735,260122948755),
    (390184423104,390184423130)⟩,⟨(80850899971,80850899976),
    (1788433496594,1788433496653),
    (1586520166651,1586520166707)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010100 :=
  adaptiveCornerCheck_split box_00100000000010100 true check_001000000000101000 check_001000000000101001

private def box_00100000000010101 : RayRectangle := box_0010000000001010.half false true

private def box_001000000000101010 : RayRectangle := box_00100000000010101.half true false

private def pw212 := cornerPower qLo qHi (91601/33554432:ℚ) (863762617,863762620) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33528367/33554432:ℚ) (9987690847953,9987690847956) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (31745489/33554432:ℚ) (9159111120090,9159111120098) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1743407/33554432:ℚ) (92119518420,92119518426) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw158,pw152,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (169925/33554432:ℚ) (2300012983,2300012986) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33450043/33554432:ℚ) (9950736154000,9950736154004) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (31561669/33554432:ℚ) (9075194819977,9075194819986) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1927227/33554432:ℚ) (107982046166,107982046172) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw86,pw152,![pw216,pw217,pw218,pw219]⟩

private def gap29Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000000101010 : Fin 3 → ℚ := ![(57535/131072:ℚ), (3911045/8388608:ℚ), (-580911/32768:ℚ)]

private def mixed_001000000000101010 : ℚ := (-4787/256:ℚ)

private def form_001000000000101010 : CornerBilinear := cornerBilinearOf 1 shift_001000000000101010 mixed_001000000000101010

private theorem check_001000000000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000000101010) (cross:=mixed_001000000000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000000101010) (ps:=profiles) box_001000000000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt42 pt36 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap22Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_001000000000101011 : RayRectangle := box_00100000000010101.half true true

private def box_0010000000001010110 : RayRectangle := box_001000000000101011.half false false

private def box_00100000000010101100 : RayRectangle := box_0010000000001010110.half false false

private def box_001000000000101011000 : RayRectangle := box_00100000000010101100.half true false

private def pw220 := cornerPower qLo qHi (3/1024:ℚ) (966065892,966065895) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (109889/33554432:ℚ) (1152635629,1152635632) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (33542847/33554432:ℚ) (9994528312601,9994528312604) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (31731009/33554432:ℚ) (9152490465755,9152490465763) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1725119/33554432:ℚ) (90592649917,90592649923) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw158,pw220,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (483/512:ℚ) (9117258399952,9117258399961) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (110357/33554432:ℚ) (1160425728,1160425732) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (33509611/33554432:ℚ) (9978836821073,9978836821076) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (31698709/33554432:ℚ) (9137728384940,9137728384948) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1790187/33554432:ℚ) (96067859734,96067859740) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw225,pw152,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (32307/8388608:ℚ) (1490312029,1490312032) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (8380877/8388608:ℚ) (9985396812260,9985396812263) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (7921203/8388608:ℚ) (9131379740222,9131379740231) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (442829/8388608:ℚ) (94467746957,94467746963) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw225,pw220,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower (2-qHi) (2-qLo) (512/483:ℚ) (10244951909422,10244951909431) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-483/512:ℚ) pw234.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-483/512:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(483/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw235 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (3/1024:ℚ) pw169.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((3/1024:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000000101011000 : Fin 3 → ℚ := ![(7589/16384:ℚ), (8208631/16777216:ℚ), (-71019/4096:ℚ)]

private def mixed_001000000000101011000 : ℚ := (-583/32:ℚ)

private def form_001000000000101011000 : CornerBilinear := cornerBilinearOf 1 shift_001000000000101011000 mixed_001000000000101011000

private theorem check_001000000000101011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000000101011000) (cross:=mixed_001000000000101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000000101011000) (ps:=profiles) box_001000000000101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_001000000000101011001 : RayRectangle := box_00100000000010101100.half true true

private theorem check_001000000000101011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101011001 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000101011001) (main:=1) ![⟨(9132222051412,9132222051420),
    (9676371313717,9676371313726),
    (9664671430177,9664671430186)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1233431116,1233431120),
    (329750491655,329750491678),
    (390184423104,390184423130)⟩,⟨(92931593759,92931593765),
    (1807733142979,1807733143039),
    (1749383462102,1749383462160)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000000010101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010101100 :=
  adaptiveCornerCheck_split box_00100000000010101100 true check_001000000000101011000 check_001000000000101011001

private def box_00100000000010101101 : RayRectangle := box_0010000000001010110.half false true

private def pw236 := cornerPower qLo qHi (37147/8388608:ℚ) (1859383228,1859383232) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (8384229/8388608:ℚ) (9991727482045,9991727482048) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (7917851/8388608:ℚ) (9125256031804,9125256031812) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (437989/8388608:ℚ) (92836501962,92836501968) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw225,pw137,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (241/256:ℚ) (9087358276476,9087358276484) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (129713/33554432:ℚ) (1499186808,1499186811) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (33490255/33554432:ℚ) (9969702595009,9969702595012) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (31652529/33554432:ℚ) (9116638002226,9116638002235) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1836367/33554432:ℚ) (100025219592,100025219598) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw240,pw152,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (2639/524288:ℚ) (2277976775,2277976779) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (523697/524288:ℚ) (9982139511910,9982139511913) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (494159/524288:ℚ) (9104610662790,9104610662799) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (28081/524288:ℚ) (96663667972,96663667978) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw240,pw137,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (256/241:ℚ) (10253768220367,10253768220376) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-483/512:ℚ) (-241/256:ℚ) pw249.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-483/512:ℚ):ℝ) ((-241/256:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(241/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw169.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000000010101101 : Fin 3 → ℚ := ![(3591/8192:ℚ), (3907979/8388608:ℚ), (-465279/32768:ℚ)]

private def mixed_00100000000010101101 : ℚ := (-119/8:ℚ)

private def form_00100000000010101101 : CornerBilinear := cornerBilinearOf 1 shift_00100000000010101101 mixed_00100000000010101101

private theorem check_00100000000010101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000010101101) (cross:=mixed_00100000000010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000010101101) (ps:=profiles) box_00100000000010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_0010000000001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001010110 :=
  adaptiveCornerCheck_split box_0010000000001010110 false check_00100000000010101100 check_00100000000010101101

private def box_0010000000001010111 : RayRectangle := box_001000000000101011.half false true

private def pw250 := cornerPower qLo qHi (52675/8388608:ℚ) (3234277557,3234277560) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8368701/8388608:ℚ) (9962413380650,9962413380653) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (7884227/8388608:ℚ) (9063912887596,9063912887605) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (471613/8388608:ℚ) (104383493618,104383493624) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw86,pw137,![pw250,pw251,pw252,pw253]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-241/256:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-241/256:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000001010111 : Fin 3 → ℚ := ![(6729/16384:ℚ), (3689633/8388608:ℚ), (-390087/32768:ℚ)]

private def mixed_0010000000001010111 : ℚ := (-199/16:ℚ)

private def form_0010000000001010111 : CornerBilinear := cornerBilinearOf 1 shift_0010000000001010111 mixed_0010000000001010111

private theorem check_0010000000001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000001010111) (cross:=mixed_0010000000001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000001010111) (ps:=profiles) box_0010000000001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt43 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_001000000000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101011 :=
  adaptiveCornerCheck_split box_001000000000101011 false check_0010000000001010110 check_0010000000001010111

private theorem check_00100000000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010101 :=
  adaptiveCornerCheck_split box_00100000000010101 true check_001000000000101010 check_001000000000101011

private theorem check_0010000000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001010 :=
  adaptiveCornerCheck_split box_0010000000001010 false check_00100000000010100 check_00100000000010101

private def box_0010000000001011 : RayRectangle := box_001000000000101.half true true

private def box_00100000000010110 : RayRectangle := box_0010000000001011.half false false

private theorem check_00100000000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010110 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000010110) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(73146957020,73146957025),
    (1749383462102,1749383462160),
    (1500487660462,1500487660517)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000000010111 : RayRectangle := box_0010000000001011.half false true

private def box_001000000000101110 : RayRectangle := box_00100000000010111.half false false

private def box_0010000000001011100 : RayRectangle := box_001000000000101110.half true false

private def box_00100000000010111000 : RayRectangle := box_0010000000001011100.half false false

private theorem check_00100000000010111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010111000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000010111000) (main:=1) ![⟨(9132222051412,9132222051420),
    (9676371313717,9676371313726),
    (9664671430177,9664671430186)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2170844415,2170844418),
    (390184423104,390184423130),
    (494625737483,494625737513)⟩,⟨(88835878933,88835878939),
    (1788433496594,1788433496653),
    (1709704882084,1709704882143)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000000010111001 : RayRectangle := box_0010000000001011100.half false true

private def box_001000000000101110010 : RayRectangle := box_00100000000010111001.half true false

private def pw254 := cornerPower qLo qHi (5/1024:ℚ) (2170844415,2170844418) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (168381/33554432:ℚ) (2266977388,2266977391) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (33549891/33554432:ℚ) (9997855117968,9997855117971) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (31658429/33554432:ℚ) (9119331526998,9119331527007) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1732163/33554432:ℚ) (91179639375,91179639381) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw225,pw254,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (94543/16777216:ℚ) (2724431354,2724431358) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (16764593/16777216:ℚ) (9988077534164,9988077534167) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (15806799/16777216:ℚ) (9098872210787,9098872210795) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (888497/16777216:ℚ) (94948153259,94948153265) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw240,pw254,![pw259,pw260,pw261,pw262]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (5/1024:ℚ) pw153.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((5/1024:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000000101110010 : Fin 3 → ℚ := ![(439/1024:ℚ), (958255/2097152:ℚ), (-24395/2048:ℚ)]

private def mixed_001000000000101110010 : ℚ := (-397/32:ℚ)

private def form_001000000000101110010 : CornerBilinear := cornerBilinearOf 1 shift_001000000000101110010 mixed_001000000000101110010

private theorem check_001000000000101110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000000101110010) (cross:=mixed_001000000000101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000000101110010) (ps:=profiles) box_001000000000101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt51 pt49 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap32Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_001000000000101110011 : RayRectangle := box_00100000000010111001.half true true

private theorem check_001000000000101110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101110011 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000101110011) (main:=1) ![⟨(9102303807008,9102303807017),
    (9664671430177,9664671430186),
    (9652961488704,9652961488714)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2524844014,2524844017),
    (444588936432,444588936460),
    (494625737483,494625737513)⟩,⟨(92931593759,92931593765),
    (1807733142979,1807733143039),
    (1749383462102,1749383462160)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000000010111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010111001 :=
  adaptiveCornerCheck_split box_00100000000010111001 true check_001000000000101110010 check_001000000000101110011

private theorem check_0010000000001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001011100 :=
  adaptiveCornerCheck_split box_0010000000001011100 false check_00100000000010111000 check_00100000000010111001

private def box_0010000000001011101 : RayRectangle := box_001000000000101110.half true true

private theorem check_0010000000001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001011101 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001011101) (main:=1) ![⟨(9117258399952,9117258399961),
    (9676371313717,9676371313726),
    (9652961488704,9652961488714)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3700293352,3700293355),
    (494625737483,494625737513),
    (585276634656,585276634690)⟩,⟨(86143427828,86143427834),
    (1788433496594,1788433496653),
    (1669361864012,1669361864069)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101110 :=
  adaptiveCornerCheck_split box_001000000000101110 true check_0010000000001011100 check_0010000000001011101

private def box_001000000000101111 : RayRectangle := box_00100000000010111.half false true

private def box_0010000000001011110 : RayRectangle := box_001000000000101111.half true false

private def pw263 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (104811/16777216:ℚ) (3208089718,3208089721) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (16770709/16777216:ℚ) (9993853461143,9993853461146) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (15800683/16777216:ℚ) (9093292894914,9093292894923) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (878229/16777216:ℚ) (93214897693,93214897699) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw240,pw263,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (252725/33554432:ℚ) (4314827537,4314827540) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (33498315/33554432:ℚ) (9973505787880,9973505787883) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (31513397/33554432:ℚ) (9053205291318,9053205291327) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (1844427/33554432:ℚ) (100721943780,100721943787) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw86,pw263,![pw268,pw269,pw270,pw271]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw153.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000001011110 : Fin 3 → ℚ := ![(13165/32768:ℚ), (3620563/8388608:ℚ), (-321017/32768:ℚ)]

private def mixed_0010000000001011110 : ℚ := (-1299/128:ℚ)

private def form_0010000000001011110 : CornerBilinear := cornerBilinearOf 1 shift_0010000000001011110 mixed_0010000000001011110

private theorem check_0010000000001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000001011110) (cross:=mixed_0010000000001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000001011110) (ps:=profiles) box_0010000000001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap34Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_0010000000001011111 : RayRectangle := box_001000000000101111.half true true

private def box_00100000000010111110 : RayRectangle := box_0010000000001011111.half false false

private def box_001000000000101111100 : RayRectangle := box_00100000000010111110.half true false

private def box_0010000000001011111000 : RayRectangle := box_001000000000101111100.half false false

private theorem check_0010000000001011111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001011111000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001011111000) (main:=1) ![⟨(9079888910832,9079888910841),
    (9652961488704,9652961488714),
    (9647102737018,9647102737027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3290217737,3290217740),
    (494625737483,494625737513),
    (541300056326,541300056358)⟩,⟨(94311922671,94311922676),
    (1807733142979,1807733143039),
    (1768984933627,1768984933686)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000001011111001 : RayRectangle := box_001000000000101111100.half false true

private def pw272 := cornerPower qLo qHi (963/1024:ℚ) (9072421812254,9072421812263) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (220281/33554432:ℚ) (3470458708,3470458711) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (33530759/33554432:ℚ) (9988820232701,9988820232704) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (31579257/33554432:ℚ) (9083211641552,9083211641561) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1778567/33554432:ℚ) (95081401256,95081401262) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw272,pw263,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (7/1024:ℚ) (3700293352,3700293355) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (241281/33554432:ℚ) (4009275895,4009275898) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33542527/33554432:ℚ) (9994377189749,9994377189752) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (31567489/33554432:ℚ) (9077847356632,9077847356641) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (1757567/33554432:ℚ) (93308196971,93308196977) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw272,pw277,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (481/512:ℚ) (9057494418250,9057494418259) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (57755/8388608:ℚ) (3742416182,3742416186) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (8380005/8388608:ℚ) (9983750174308,9983750174311) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (7889307/8388608:ℚ) (9073170972001,9073170972010) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (450149/8388608:ℚ) (96954699318,96954699324) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw282,pw263,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (63041/8388608:ℚ) (4299656511,4299656514) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (8382911/8388608:ℚ) (9989238098116,9989238098119) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (7886401/8388608:ℚ) (9067874483345,9067874483354) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (444863/8388608:ℚ) (95156399449,95156399455) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw282,pw277,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower (2-qHi) (2-qLo) (512/481:ℚ) (10262610451968,10262610451978) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-963/1024:ℚ) (-481/512:ℚ) pw291.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-963/1024:ℚ):ℝ) ((-481/512:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(481/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw292 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (7/1024:ℚ) pw292.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((7/1024:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000001011111001 : Fin 3 → ℚ := ![(6509/16384:ℚ), (3586655/8388608:ℚ), (-17911/2048:ℚ)]

private def mixed_0010000000001011111001 : ℚ := (-9:ℚ)

private def form_0010000000001011111001 : CornerBilinear := cornerBilinearOf 1 shift_0010000000001011111001 mixed_0010000000001011111001

private theorem check_0010000000001011111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001011111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000001011111001) (cross:=mixed_0010000000001011111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000001011111001) (ps:=profiles) box_0010000000001011111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_001000000000101111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101111100 :=
  adaptiveCornerCheck_split box_001000000000101111100 false check_0010000000001011111000 check_0010000000001011111001

private def box_001000000000101111101 : RayRectangle := box_00100000000010111110.half true true

private theorem check_001000000000101111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101111101 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000101111101) (main:=1) ![⟨(9072421812254,9072421812263),
    (9652961488704,9652961488714),
    (9641241459759,9641241459768)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4127876933,4127876937),
    (541300056326,541300056358),
    (585276634656,585276634690)⟩,⟨(92931593759,92931593765),
    (1807733142979,1807733143039),
    (1749383462102,1749383462160)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000000010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010111110 :=
  adaptiveCornerCheck_split box_00100000000010111110 true check_001000000000101111100 check_001000000000101111101

private def box_00100000000010111111 : RayRectangle := box_0010000000001011111.half false true

private def pw293 := cornerPower qLo qHi (273571/33554432:ℚ) (4892386820,4892386823) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (33543005/33554432:ℚ) (9994602929820,9994602929823) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (31534243/33554432:ℚ) (9062698934010,9062698934019) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1758045/33554432:ℚ) (93348421349,93348421355) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw282,pw84,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (147899/16777216:ℚ) (5537209027,5537209030) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (16760389/16777216:ℚ) (9984108007403,9984108007407) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (15745467/16777216:ℚ) (9042979349082,9042979349091) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (900677/16777216:ℚ) (97019397823,97019397829) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw86,pw84,![pw297,pw298,pw299,pw300]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (-481/512:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-481/512:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (1/128:ℚ) pw292.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000000010111111 : Fin 3 → ℚ := ![(12629/32768:ℚ), (3493495/8388608:ℚ), (-260865/32768:ℚ)]

private def mixed_00100000000010111111 : ℚ := (-261/32:ℚ)

private def form_00100000000010111111 : CornerBilinear := cornerBilinearOf 1 shift_00100000000010111111 mixed_00100000000010111111

private theorem check_00100000000010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000010111111) (cross:=mixed_00100000000010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000010111111) (ps:=profiles) box_00100000000010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_0010000000001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001011111 :=
  adaptiveCornerCheck_split box_0010000000001011111 false check_00100000000010111110 check_00100000000010111111

private theorem check_001000000000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101111 :=
  adaptiveCornerCheck_split box_001000000000101111 true check_0010000000001011110 check_0010000000001011111

private theorem check_00100000000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010111 :=
  adaptiveCornerCheck_split box_00100000000010111 false check_001000000000101110 check_001000000000101111

private theorem check_0010000000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001011 :=
  adaptiveCornerCheck_split box_0010000000001011 false check_00100000000010110 check_00100000000010111

private theorem check_001000000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000101 :=
  adaptiveCornerCheck_split box_001000000000101 true check_0010000000001010 check_0010000000001011

private theorem check_00100000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000010 :=
  adaptiveCornerCheck_split box_00100000000010 false check_001000000000100 check_001000000000101

private def box_00100000000011 : RayRectangle := box_0010000000001.half true true

private def box_001000000000110 : RayRectangle := box_00100000000011.half false false

private theorem check_001000000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000110 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000110) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(33302640183,33302640187),
    (1500487660462,1500487660517),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000000111 : RayRectangle := box_00100000000011.half false true

private def box_0010000000001110 : RayRectangle := box_001000000000111.half true false

private def box_00100000000011100 : RayRectangle := box_0010000000001110.half false false

private theorem check_00100000000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000011100 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000011100) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6512533247,6512533250),
    (585276634656,585276634690),
    (741938606226,741938606264)⟩,⟨(63325220020,63325220025),
    (1669361864012,1669361864069),
    (1410801822968,1410801823021)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000000011101 : RayRectangle := box_0010000000001110.half false true

private def box_001000000000111010 : RayRectangle := box_00100000000011101.half false false

private theorem check_001000000000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000111010 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000111010) (main:=1) ![⟨(9117258399952,9117258399961),
    (9676371313717,9676371313726),
    (9652961488704,9652961488714)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6512533247,6512533250),
    (585276634656,585276634690),
    (741938606226,741938606264)⟩,⟨(78251337374,78251337380),
    (1749383462102,1749383462160),
    (1586520166651,1586520166707)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000000111011 : RayRectangle := box_00100000000011101.half false true

private def box_0010000000001110110 : RayRectangle := box_001000000000111011.half true false

private def box_00100000000011101100 : RayRectangle := box_0010000000001110110.half false false

private theorem check_00100000000011101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000011101100 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000011101100) (main:=1) ![⟨(9072421812254,9072421812263),
    (9652961488704,9652961488714),
    (9641241459759,9641241459768)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5510944619,5510944623),
    (585276634656,585276634690),
    (666883404649,666883404685)⟩,⟨(88835878933,88835878939),
    (1788433496594,1788433496653),
    (1709704882084,1709704882143)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000000011101101 : RayRectangle := box_0010000000001110110.half false true

private def box_001000000000111011010 : RayRectangle := box_00100000000011101101.half true false

private def box_0010000000001110110100 : RayRectangle := box_001000000000111011010.half false false

private theorem check_0010000000001110110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001110110100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001110110100) (main:=1) ![⟨(9050034123801,9050034123811),
    (9641241459759,9641241459768),
    (9635377653211,9635377653221)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5033633571,5033633574),
    (585276634656,585276634690),
    (627023032429,627023032463)⟩,⟨(94311922671,94311922676),
    (1807733142979,1807733143039),
    (1768984933627,1768984933686)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000001110110101 : RayRectangle := box_001000000000111011010.half false true

private def pw301 := cornerPower qLo qHi (961/1024:ℚ) (9042576098375,9042576098384) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (284653/33554432:ℚ) (5210202308,5210202311) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33531923/33554432:ℚ) (9989369833296,9989369833299) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (31512557/33554432:ℚ) (9052822817211,9052822817220) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1779731/33554432:ℚ) (95180047472,95180047478) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw301,pw84,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (9/1024:ℚ) (5510944619,5510944623) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (306419/33554432:ℚ) (5855625173,5855625176) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (33542925/33554432:ℚ) (9994565148924,9994565148927) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (31501555/33554432:ℚ) (9047813867675,9047813867684) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1757965/33554432:ℚ) (93341688790,93341688796) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw301,pw306,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (158839/16777216:ℚ) (6200288933,6200288936) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (16765833/16777216:ℚ) (9989248485813,9989248485816) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (15740023/16777216:ℚ) (9038024286105,9038024286114) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (889737/16777216:ℚ) (95158264089,95158264095) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw86,pw306,![pw311,pw312,pw313,pw314]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-961/1024:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-961/1024:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (9/1024:ℚ) pw139.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((9/1024:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000001110110101 : Fin 3 → ℚ := ![(6151/16384:ℚ), (3416389/8388608:ℚ), (-14367/2048:ℚ)]

private def mixed_0010000000001110110101 : ℚ := (-57/8:ℚ)

private def form_0010000000001110110101 : CornerBilinear := cornerBilinearOf 1 shift_0010000000001110110101 mixed_0010000000001110110101

private theorem check_0010000000001110110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001110110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000001110110101) (cross:=mixed_0010000000001110110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000001110110101) (ps:=profiles) box_0010000000001110110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_001000000000111011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000111011010 :=
  adaptiveCornerCheck_split box_001000000000111011010 false check_0010000000001110110100 check_0010000000001110110101

private def box_001000000000111011011 : RayRectangle := box_00100000000011101101.half true true

private theorem check_001000000000111011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000111011011 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000111011011) (main:=1) ![⟨(9042576098375,9042576098384),
    (9641241459759,9641241459768),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6004027920,6004027923),
    (627023032429,627023032463),
    (666883404649,666883404685)⟩,⟨(92931593759,92931593765),
    (1807733142979,1807733143039),
    (1749383462102,1749383462160)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000000011101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000011101101 :=
  adaptiveCornerCheck_split box_00100000000011101101 true check_001000000000111011010 check_001000000000111011011

private theorem check_0010000000001110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001110110 :=
  adaptiveCornerCheck_split box_0010000000001110110 false check_00100000000011101100 check_00100000000011101101

private def box_0010000000001110111 : RayRectangle := box_001000000000111011.half true true

private theorem check_0010000000001110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001110111 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001110111) (main:=1) ![⟨(9057494418250,9057494418259),
    (9652961488704,9652961488714),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7574532044,7574532048),
    (666883404649,666883404685),
    (741938606226,741938606264)⟩,⟨(86143427828,86143427834),
    (1788433496594,1788433496653),
    (1669361864012,1669361864069)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000111011 :=
  adaptiveCornerCheck_split box_001000000000111011 true check_0010000000001110110 check_0010000000001110111

private theorem check_00100000000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000011101 :=
  adaptiveCornerCheck_split box_00100000000011101 false check_001000000000111010 check_001000000000111011

private theorem check_0010000000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001110 :=
  adaptiveCornerCheck_split box_0010000000001110 false check_00100000000011100 check_00100000000011101

private def box_0010000000001111 : RayRectangle := box_001000000000111.half true true

private theorem check_0010000000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001111 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001111) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(63325220020,63325220025),
    (1749383462102,1749383462160),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000111 :=
  adaptiveCornerCheck_split box_001000000000111 true check_0010000000001110 check_0010000000001111

private theorem check_00100000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000011 :=
  adaptiveCornerCheck_split box_00100000000011 false check_001000000000110 check_001000000000111

private theorem check_0010000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000001 :=
  adaptiveCornerCheck_split box_0010000000001 true check_00100000000010 check_00100000000011

private theorem check_001000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000000 :=
  adaptiveCornerCheck_split box_001000000000 false check_0010000000000 check_0010000000001

private def box_001000000001 : RayRectangle := box_00100000000.half true true

private def box_0010000000010 : RayRectangle := box_001000000001.half false false

private theorem check_0010000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000011 : RayRectangle := box_001000000001.half false true

private theorem check_0010000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000001 :=
  adaptiveCornerCheck_split box_001000000001 false check_0010000000010 check_0010000000011

private theorem check_00100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_split box_00100000000 true check_001000000000 check_001000000001

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private theorem check_00100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private def box_001000000100 : RayRectangle := box_00100000010.half false false

private def box_0010000001000 : RayRectangle := box_001000000100.half true false

private def box_00100000010000 : RayRectangle := box_0010000001000.half true false

private def box_001000000100000 : RayRectangle := box_00100000010000.half false false

private def box_0010000001000000 : RayRectangle := box_001000000100000.half true false

private def pw315 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (300447/33554432:ℚ) (5675776643,5675776647) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (33253985/33554432:ℚ) (9858454294767,9858454294771) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (31233439/33554432:ℚ) (8926063679077,8926063679087) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (2320993/33554432:ℚ) (144984957437,144984957444) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw315,pw175,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (389425/33554432:ℚ) (8562109218,8562109221) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (33296079/33554432:ℚ) (9878240615793,9878240615797) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (31191345/33554432:ℚ) (8907004328164,8907004328174) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2232015/33554432:ℚ) (136274776381,136274776388) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw315,pw137,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw324.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw324 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := 4*(pw152.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw152 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001000000 : Fin 3 → ℚ := ![(92383/262144:ℚ), (3230435/8388608:ℚ), (-276159/32768:ℚ)]

private def mixed_0010000001000000 : ℚ := (-2241/256:ℚ)

private def form_0010000001000000 : CornerBilinear := cornerBilinearOf 1 shift_0010000001000000 mixed_0010000001000000

private theorem check_0010000001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001000000) (cross:=mixed_0010000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001000000) (ps:=profiles) box_0010000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt50 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw69] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_0010000001000001 : RayRectangle := box_001000000100000.half true true

private def pw325 := cornerPower qLo qHi (240565/16777216:ℚ) (11971305517,11971305521) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (16667723/16777216:ℚ) (9896758354502,9896758354506) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (15575989/16777216:ℚ) (8889193320202,8889193320212) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (1070155/16777216:ℚ) (127507808778,127507808785) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw315,pw84,![pw325,pw326,pw327,pw328]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw153.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001000001 : Fin 3 → ℚ := ![(45013/131072:ℚ), (3162267/8388608:ℚ), (-207991/32768:ℚ)]

private def mixed_0010000001000001 : ℚ := (-6607/1024:ℚ)

private def form_0010000001000001 : CornerBilinear := cornerBilinearOf 1 shift_0010000001000001 mixed_0010000001000001

private theorem check_0010000001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001000001) (cross:=mixed_0010000001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001000001) (ps:=profiles) box_0010000001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt60 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw69] (by decide +kernel) (gx:=gap43Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_001000000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100000 :=
  adaptiveCornerCheck_split box_001000000100000 true check_0010000001000000 check_0010000001000001

private def box_001000000100001 : RayRectangle := box_00100000010000.half false true

private def pw329 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (486289/33554432:ℚ) (12175395404,12175395408) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (33068143/33554432:ℚ) (9771274270564,9771274270568) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (30894993/33554432:ℚ) (8773248017557,8773248017567) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (2659439/33554432:ℚ) (179895338434,179895338442) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw329,pw175,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (676247/33554432:ℚ) (20533689442,20533689446) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (33140329/33554432:ℚ) (9805103373203,9805103373207) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (30822807/33554432:ℚ) (8740780634245,8740780634256) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (2469481/33554432:ℚ) (159959092323,159959092331) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw329,pw84,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw338.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw338 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := 4*(pw137.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw137 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100001 : Fin 3 → ℚ := ![(38151/131072:ℚ), (5512091/16777216:ℚ), (-149209/32768:ℚ)]

private def mixed_001000000100001 : ℚ := (-9275/2048:ℚ)

private def form_001000000100001 : CornerBilinear := cornerBilinearOf 1 shift_001000000100001 mixed_001000000100001

private theorem check_001000000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100001) (cross:=mixed_001000000100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100001) (ps:=profiles) box_001000000100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw69] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_00100000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010000 :=
  adaptiveCornerCheck_split box_00100000010000 false check_001000000100000 check_001000000100001

private def box_00100000010001 : RayRectangle := box_0010000001000.half true true

private def box_001000000100010 : RayRectangle := box_00100000010001.half false false

private def box_0010000001000100 : RayRectangle := box_001000000100010.half false false

private def box_00100000010001000 : RayRectangle := box_0010000001000100.half true false

private def box_001000000100010000 : RayRectangle := box_00100000010001000.half false false

private def box_0010000001000100000 : RayRectangle := box_001000000100010000.half true false

private def pw339 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (169883/16777216:ℚ) (6897336043,6897336047) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16771173/16777216:ℚ) (9994291711260,9994291711263) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (15734683/16777216:ℚ) (9033164856540,9033164856550) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (878693/16777216:ℚ) (93292967234,93292967240) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw86,pw339,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (239/256:ℚ) (8968120748267,8968120748277) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (10655/1048576:ℚ) (6935792629,6935792632) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (1046113/1048576:ℚ) (9962796403442,9962796403445) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (981407/1048576:ℚ) (9003909484240,9003909484249) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (58977/1048576:ℚ) (104454715880,104454715886) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw344,pw84,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (385739/33554432:ℚ) (8434016127,8434016131) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (33496373/33554432:ℚ) (9972589386499,9972589386502) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (31384267/33554432:ℚ) (8994479052050,8994479052059) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1842485/33554432:ℚ) (100553909821,100553909827) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw344,pw339,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower (2-qHi) (2-qLo) (256/239:ℚ) (10289293978720,10289293978730) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-239/256:ℚ) pw353.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-239/256:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw353 (B:=(239/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw139.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001000100000 : Fin 3 → ℚ := ![(11809/32768:ℚ), (3298485/8388608:ℚ), (-12865/2048:ℚ)]

private def mixed_0010000001000100000 : ℚ := (-811/128:ℚ)

private def form_0010000001000100000 : CornerBilinear := cornerBilinearOf 1 shift_0010000001000100000 mixed_0010000001000100000

private theorem check_0010000001000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001000100000) (cross:=mixed_0010000001000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001000100000) (ps:=profiles) box_0010000001000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_0010000001000100001 : RayRectangle := box_001000000100010000.half true true

private def box_00100000010001000010 : RayRectangle := box_0010000001000100001.half false false

private def box_001000000100010000100 : RayRectangle := box_00100000010001000010.half true false

private def pw354 := cornerPower qLo qHi (11/1024:ℚ) (7574532044,7574532048) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (5657/524288:ℚ) (7627891980,7627891983) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (524263/524288:ℚ) (9999244241524,9999244241527) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (491545/524288:ℚ) (9028394636002,9028394636011) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (27111/524288:ℚ) (91425132138,91425132144) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw86,pw354,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (479/512:ℚ) (8997875622734,8997875622744) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (362653/33554432:ℚ) (7648104706,7648104710) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (33519459/33554432:ℚ) (9983485343099,9983485343102) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (31426717/33554432:ℚ) (9013769062132,9013769062142) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1800035/33554432:ℚ) (96906825853,96906825859) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw359,pw339,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (192563/16777216:ℚ) (8412782784,8412782787) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (16764877/16777216:ℚ) (9988345715391,9988345715394) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (15708211/16777216:ℚ) (9009089436192,9009089436201) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (888781/16777216:ℚ) (94996260283,94996260289) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw359,pw354,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower (2-qHi) (2-qLo) (512/479:ℚ) (10280373199411,10280373199421) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-479/512:ℚ) pw368.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-479/512:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw368 (B:=(479/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw369 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (11/1024:ℚ) pw369.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw369 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100010000100 : Fin 3 → ℚ := ![(11791/32768:ℚ), (3295655/8388608:ℚ), (-48789/8192:ℚ)]

private def mixed_001000000100010000100 : ℚ := (-191/32:ℚ)

private def form_001000000100010000100 : CornerBilinear := cornerBilinearOf 1 shift_001000000100010000100 mixed_001000000100010000100

private theorem check_001000000100010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100010000100) (cross:=mixed_001000000100010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100010000100) (ps:=profiles) box_001000000100010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw16,pw85] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_001000000100010000101 : RayRectangle := box_00100000010001000010.half true true

private theorem check_001000000100010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000000100010000101) (main:=1) ![⟨(9012766696691,9012766696700),
    (9629511313651,9629511313660),
    (9617771020543,9617771020553)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8127439668,8127439671),
    (705120074066,705120074103),
    (741938606226,741938606264)⟩,⟨(92931593759,92931593765),
    (1807733142979,1807733143039),
    (1749383462102,1749383462160)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000010001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001000010 :=
  adaptiveCornerCheck_split box_00100000010001000010 true check_001000000100010000100 check_001000000100010000101

private def box_00100000010001000011 : RayRectangle := box_0010000001000100001.half false true

private def pw370 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (407769/33554432:ℚ) (9210108834,9210108837) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (33539879/33554432:ℚ) (9993126680518,9993126680521) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (31406297/33554432:ℚ) (9004487959160,9004487959169) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (1754919/33554432:ℚ) (93085479944,93085479949) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw359,pw370,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (215601/16777216:ℚ) (10062973996,10062974000) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (16758223/16777216:ℚ) (9982063040875,9982063040878) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (15682097/16777216:ℚ) (8985362847869,8985362847879) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (898511/16777216:ℚ) (96649857984,96649857990) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw344,pw370,![pw375,pw376,pw377,pw378]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (-479/512:ℚ) (-239/256:ℚ) pw353.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-479/512:ℚ):ℝ) ((-239/256:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw353 (B:=(239/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (3/256:ℚ) pw369.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw369 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000010001000011 : Fin 3 → ℚ := ![(11417/32768:ℚ), (3206507/8388608:ℚ), (-178561/32768:ℚ)]

private def mixed_00100000010001000011 : ℚ := (-347/64:ℚ)

private def form_00100000010001000011 : CornerBilinear := cornerBilinearOf 1 shift_00100000010001000011 mixed_00100000010001000011

private theorem check_00100000010001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000010001000011) (cross:=mixed_00100000010001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000010001000011) (ps:=profiles) box_00100000010001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt71 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_0010000001000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000100001 :=
  adaptiveCornerCheck_split box_0010000001000100001 false check_00100000010001000010 check_00100000010001000011

private theorem check_001000000100010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010000 :=
  adaptiveCornerCheck_split box_001000000100010000 true check_0010000001000100000 check_0010000001000100001

private def box_001000000100010001 : RayRectangle := box_00100000010001000.half false true

private def pw379 := cornerPower qLo qHi (119/128:ℚ) (8908720203670,8908720203680) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (193483/16777216:ℚ) (8476576764,8476576767) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (16714805/16777216:ℚ) (9941103808507,9941103808511) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (15659979/16777216:ℚ) (8965285002553,8965285002562) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (986165/16777216:ℚ) (112014748991,112014748998) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw379,pw84,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (239279/16777216:ℚ) (11870033616,11870033619) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (16734545/16777216:ℚ) (9959718223707,9959718223710) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (15640239/16777216:ℚ) (8947379814366,8947379814376) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (940369/16777216:ℚ) (103882813650,103882813656) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw379,pw370,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower (2-qHi) (2-qLo) (128/119:ℚ) (10307215014260,10307215014271) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (-239/256:ℚ) (-119/128:ℚ) pw388.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-239/256:ℚ):ℝ) ((-119/128:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(119/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw139.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100010001 : Fin 3 → ℚ := ![(11115/32768:ℚ), (3133303/8388608:ℚ), (-86839/16384:ℚ)]

private def mixed_001000000100010001 : ℚ := (-675/128:ℚ)

private def form_001000000100010001 : CornerBilinear := cornerBilinearOf 1 shift_001000000100010001 mixed_001000000100010001

private theorem check_001000000100010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100010001) (cross:=mixed_001000000100010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100010001) (ps:=profiles) box_001000000100010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_00100000010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001000 :=
  adaptiveCornerCheck_split box_00100000010001000 false check_001000000100010000 check_001000000100010001

private def box_00100000010001001 : RayRectangle := box_0010000001000100.half true true

private def box_001000000100010010 : RayRectangle := box_00100000010001001.half false false

private def box_0010000001000100100 : RayRectangle := box_001000000100010010.half true false

private def box_00100000010001001000 : RayRectangle := box_0010000001000100100.half false false

private theorem check_00100000010001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001001000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000010001001000) (main:=1) ![⟨(9012766696691,9012766696700),
    (9629511313651,9629511313660),
    (9617771020543,9617771020553)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9870653213,9870653217),
    (741938606226,741938606264),
    (811950084490,811950084530)⟩,⟨(88835878933,88835878939),
    (1788433496594,1788433496653),
    (1709704882084,1709704882143)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000010001001001 : RayRectangle := box_0010000001000100100.half false true

private def box_001000000100010010010 : RayRectangle := box_00100000010001001001.half true false

private def pw389 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (215287/16777216:ℚ) (10039755229,10039755233) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (16774921/16777216:ℚ) (9997831974384,9997831974387) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (15698167/16777216:ℚ) (8999960952733,8999960952742) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (866057/16777216:ℚ) (91175551284,91175551290) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw359,pw389,![pw390,pw391,pw392,pw393]⟩

private def pw394 := cornerPower qLo qHi (227083/16777216:ℚ) (10925508548,10925508552) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (16763125/16777216:ℚ) (9986691343995,9986691343998) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (15677195/16777216:ℚ) (8980911576485,8980911576495) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (887029/16777216:ℚ) (94699630805,94699630811) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw344,pw389,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap56Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw398.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw398 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100010010010 : Fin 3 → ℚ := ![(11243/32768:ℚ), (791579/2097152:ℚ), (-41291/8192:ℚ)]

private def mixed_001000000100010010010 : ℚ := (-159/32:ℚ)

private def form_001000000100010010010 : CornerBilinear := cornerBilinearOf 1 shift_001000000100010010010 mixed_001000000100010010010

private theorem check_001000000100010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100010010010) (cross:=mixed_001000000100010010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100010010010) (ps:=profiles) box_001000000100010010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt79 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap52Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_001000000100010010011 : RayRectangle := box_00100000010001001001.half true true

private theorem check_001000000100010010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010010011 :=
  adaptiveCornerCheck_omitted (r:=box_001000000100010010011) (main:=1) ![⟨(8982993638613,8982993638622),
    (9617771020543,9617771020553),
    (9606020550445,9606020550456)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(10479102518,10479102521),
    (777503760933,777503760972),
    (811950084490,811950084530)⟩,⟨(92931593759,92931593765),
    (1807733142979,1807733143039),
    (1749383462102,1749383462160)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000010001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001001001 :=
  adaptiveCornerCheck_split box_00100000010001001001 true check_001000000100010010010 check_001000000100010010011

private theorem check_0010000001000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000100100 :=
  adaptiveCornerCheck_split box_0010000001000100100 false check_00100000010001001000 check_00100000010001001001

private def box_0010000001000100101 : RayRectangle := box_001000000100010010.half true true

private theorem check_0010000001000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000100101 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001000100101) (main:=1) ![⟨(8997875622734,8997875622744),
    (9629511313651,9629511313660),
    (9606020550445,9606020550456)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(12383630803,12383630807),
    (811950084490,811950084530),
    (877914951986,877914952028)⟩,⟨(86143427828,86143427834),
    (1788433496594,1788433496653),
    (1669361864012,1669361864069)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000100010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010010 :=
  adaptiveCornerCheck_split box_001000000100010010 true check_0010000001000100100 check_0010000001000100101

private def box_001000000100010011 : RayRectangle := box_00100000010001001.half false true

private def box_0010000001000100110 : RayRectangle := box_001000000100010011.half true false

private def pw399 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (238637/16777216:ℚ) (11819595331,11819595334) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (16767955/16777216:ℚ) (9991252441565,9991252441568) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (15672365/16777216:ℚ) (8976526481103,8976526481112) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (875475/16777216:ℚ) (92752024746,92752024752) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw344,pw399,![pw400,pw401,pw402,pw403]⟩

private def pw404 := cornerPower qLo qHi (131301/8388608:ℚ) (13755425957,13755425960) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (8371995/8388608:ℚ) (9968629210033,9968629210036) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (7815397/8388608:ℚ) (8938817390544,8938817390553) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (458523/8388608:ℚ) (99828886725,99828886731) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw379,pw399,![pw404,pw405,pw406,pw407]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw398.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw398 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001000100110 : Fin 3 → ℚ := ![(2703/8192:ℚ), (3063739/8388608:ℚ), (-75245/16384:ℚ)]

private def mixed_0010000001000100110 : ℚ := (-287/64:ℚ)

private def form_0010000001000100110 : CornerBilinear := cornerBilinearOf 1 shift_0010000001000100110 mixed_0010000001000100110

private theorem check_0010000001000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001000100110) (cross:=mixed_0010000001000100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001000100110) (ps:=profiles) box_0010000001000100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap54Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_0010000001000100111 : RayRectangle := box_001000000100010011.half true true

private def box_00100000010001001110 : RayRectangle := box_0010000001000100111.half false false

private def box_001000000100010011100 : RayRectangle := box_00100000010001001110.half false false

private theorem check_001000000100010011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010011100 :=
  adaptiveCornerCheck_omitted (r:=box_001000000100010011100) (main:=1) ![⟨(8960687714494,8960687714503),
    (9606020550445,9606020550456),
    (9600141489613,9600141489623)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(12383630803,12383630807),
    (811950084490,811950084530),
    (877914951986,877914952028)⟩,⟨(92931593759,92931593765),
    (1807733142979,1807733143039),
    (1749383462102,1749383462160)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000100010011101 : RayRectangle := box_00100000010001001110.half false true

private def pw408 := cornerPower qLo qHi (955/1024:ℚ) (8953256955645,8953256955655) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (244601/16777216:ℚ) (12291195178,12291195182) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (16761991/16777216:ℚ) (9985620589029,9985620589032) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (15661945/16777216:ℚ) (8967068988283,8967068988292) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (885895/16777216:ℚ) (94507816910,94507816916) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw408,pw399,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower qLo qHi (535957/33554432:ℚ) (14204461059,14204461063) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (33542763/33554432:ℚ) (9994488642771,9994488642774) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (31305109/33554432:ℚ) (8958549051893,8958549051902) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (1725035/33554432:ℚ) (90585658487,90585658493) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw408,pw68,![pw413,pw414,pw415,pw416]⟩

private def pw417 := cornerPower qLo qHi (477/512:ℚ) (8938402264698,8938402264708) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (501167/33554432:ℚ) (12771064440,12771064443) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (33512017/33554432:ℚ) (9979972444306,9979972444309) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (31303087/33554432:ℚ) (8957631956749,8957631956758) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1792593/33554432:ℚ) (96272581955,96272581961) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw417,pw399,![pw418,pw419,pw420,pw421]⟩

private def pw422 := cornerPower qLo qHi (274027/16777216:ℚ) (14715954720,14715954723) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (16765333/16777216:ℚ) (9988776321794,9988776321797) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (15642219/16777216:ℚ) (8949175179348,8949175179357) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (872853/16777216:ℚ) (92312128174,92312128180) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw417,pw68,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower (2-qHi) (2-qLo) (512/477:ℚ) (10298241205635,10298241205646) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (-955/1024:ℚ) (-477/512:ℚ) pw426.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-955/1024:ℚ):ℝ) ((-477/512:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(477/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw427 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (1/64:ℚ) pw427.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw427 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100010011101 : Fin 3 → ℚ := ![(5343/16384:ℚ), (758893/2097152:ℚ), (-140047/32768:ℚ)]

private def mixed_001000000100010011101 : ℚ := (-33/8:ℚ)

private def form_001000000100010011101 : CornerBilinear := cornerBilinearOf 1 shift_001000000100010011101 mixed_001000000100010011101

private theorem check_001000000100010011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100010011101) (cross:=mixed_001000000100010011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100010011101) (ps:=profiles) box_001000000100010011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_00100000010001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001001110 :=
  adaptiveCornerCheck_split box_00100000010001001110 false check_001000000100010011100 check_001000000100010011101

private def box_00100000010001001111 : RayRectangle := box_0010000001000100111.half false true

private def pw428 := cornerPower qLo qHi (572345/33554432:ℚ) (15763058403,15763058406) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (33506375/33554432:ℚ) (9977309516077,9977309516080) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (31243193/33554432:ℚ) (8930482247485,8930482247495) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (1786951/33554432:ℚ) (95792768031,95792768037) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw379,pw68,![pw428,pw429,pw430,pw431]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (-477/512:ℚ) (-119/128:ℚ) pw388.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-477/512:ℚ):ℝ) ((-119/128:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(119/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000010001001111 : Fin 3 → ℚ := ![(10509/32768:ℚ), (5986715/16777216:ℚ), (-135277/32768:ℚ)]

private def mixed_00100000010001001111 : ℚ := (-127/32:ℚ)

private def form_00100000010001001111 : CornerBilinear := cornerBilinearOf 1 shift_00100000010001001111 mixed_00100000010001001111

private theorem check_00100000010001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000010001001111) (cross:=mixed_00100000010001001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000010001001111) (ps:=profiles) box_00100000010001001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt82 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap60Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_0010000001000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000100111 :=
  adaptiveCornerCheck_split box_0010000001000100111 false check_00100000010001001110 check_00100000010001001111

private theorem check_001000000100010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010011 :=
  adaptiveCornerCheck_split box_001000000100010011 true check_0010000001000100110 check_0010000001000100111

private theorem check_00100000010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001001 :=
  adaptiveCornerCheck_split box_00100000010001001 false check_001000000100010010 check_001000000100010011

private theorem check_0010000001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000100 :=
  adaptiveCornerCheck_split box_0010000001000100 true check_00100000010001000 check_00100000010001001

private def box_0010000001000101 : RayRectangle := box_001000000100010.half false true

private def pw432 := cornerPower qLo qHi (670707/33554432:ℚ) (20267710439,20267710443) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (33408013/33554432:ℚ) (9930926483560,9930926483563) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (31079411/33554432:ℚ) (8856395967189,8856395967199) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1950733/33554432:ℚ) (110076931845,110076931852) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw315,pw68,![pw432,pw433,pw434,pw435]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (-119/128:ℚ) (-59/64:ℚ) pw324.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-119/128:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw324 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw139.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001000101 : Fin 3 → ℚ := ![(20553/65536:ℚ), (5869675/16777216:ℚ), (-553869/131072:ℚ)]

private def mixed_0010000001000101 : ℚ := (-2099/512:ℚ)

private def form_0010000001000101 : CornerBilinear := cornerBilinearOf 1 shift_0010000001000101 mixed_0010000001000101

private theorem check_0010000001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001000101) (cross:=mixed_0010000001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001000101) (ps:=profiles) box_0010000001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt87 pt66 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw69] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_001000000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100010 :=
  adaptiveCornerCheck_split box_001000000100010 false check_0010000001000100 check_0010000001000101

private def box_001000000100011 : RayRectangle := box_00100000010001.half false true

private def pw436 := cornerPower qLo qHi (218079/8388608:ℚ) (30740710063,30740710067) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (8301601/8388608:ℚ) (9836106438759,9836106438763) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (7689183/8388608:ℚ) (8711100782223,8711100782234) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (568353/8388608:ℚ) (140302408309,140302408316) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw329,pw68,![pw436,pw437,pw438,pw439]⟩

private def shift_001000000100011 : Fin 3 → ℚ := ![(73519/262144:ℚ), (1339197/4194304:ℚ), (-441533/131072:ℚ)]

private def mixed_001000000100011 : ℚ := (-1623/512:ℚ)

private def form_001000000100011 : CornerBilinear := cornerBilinearOf 1 shift_001000000100011 mixed_001000000100011

private theorem check_001000000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100011) (cross:=mixed_001000000100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100011) (ps:=profiles) box_001000000100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt88 pt68 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw69] (by decide +kernel) (gx:=gap46Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_00100000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010001 :=
  adaptiveCornerCheck_split box_00100000010001 false check_001000000100010 check_001000000100011

private theorem check_0010000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001000 :=
  adaptiveCornerCheck_split box_0010000001000 true check_00100000010000 check_00100000010001

private def box_0010000001001 : RayRectangle := box_001000000100.half true true

private def box_00100000010010 : RayRectangle := box_0010000001001.half false false

private def box_001000000100100 : RayRectangle := box_00100000010010.half true false

private def box_0010000001001000 : RayRectangle := box_001000000100100.half false false

private def box_00100000010010000 : RayRectangle := box_0010000001001000.half true false

private def box_001000000100100000 : RayRectangle := box_00100000010010000.half false false

private theorem check_001000000100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100100000 :=
  adaptiveCornerCheck_omitted (r:=box_001000000100100000) (main:=1) ![⟨(8997875622734,8997875622744),
    (9629511313651,9629511313660),
    (9606020550445,9606020550456)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(78251337374,78251337380),
    (1749383462102,1749383462160),
    (1586520166651,1586520166707)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000100100001 : RayRectangle := box_00100000010010000.half false true

private def box_0010000001001000010 : RayRectangle := box_001000000100100001.half false false

private theorem check_0010000001001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001001000010) (main:=1) ![⟨(8953256955645,8953256955655),
    (9606020550445,9606020550456),
    (9594259873219,9594259873229)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(86143427828,86143427834),
    (1788433496594,1788433496653),
    (1669361864012,1669361864069)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001001000011 : RayRectangle := box_001000000100100001.half false true

private def box_00100000010010000110 : RayRectangle := box_0010000001001000011.half true false

private def pw440 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (297707/16777216:ℚ) (16781866503,16781866506) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (16774421/16777216:ℚ) (9997359660666,9997359660669) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (15633131/16777216:ℚ) (8940935730804,8940935730814) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (849173/16777216:ℚ) (88374403254,88374403260) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw417,pw440,![pw441,pw442,pw443,pw444]⟩

private def pw445 := cornerPower qLo qHi (619937/33554432:ℚ) (17890492716,17890492720) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (33524319/33554432:ℚ) (9985779688828,9985779688831) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (31225249/33554432:ℚ) (8922354227055,8922354227065) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (1739359/33554432:ℚ) (91780738829,91780738835) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw379,pw440,![pw445,pw446,pw447,pw448]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw118.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000010010000110 : Fin 3 → ℚ := ![(10333/32768:ℚ), (5906547/16777216:ℚ), (-15657/4096:ℚ)]

private def mixed_00100000010010000110 : ℚ := (-29/8:ℚ)

private def form_00100000010010000110 : CornerBilinear := cornerBilinearOf 1 shift_00100000010010000110 mixed_00100000010010000110

private theorem check_00100000010010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000010010000110) (cross:=mixed_00100000010010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000010010000110) (ps:=profiles) box_00100000010010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt90 pt87 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap60Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_00100000010010000111 : RayRectangle := box_0010000001001000011.half true true

private theorem check_00100000010010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010010000111 :=
  adaptiveCornerCheck_omitted (r:=box_00100000010010000111) (main:=1) ![⟨(8923556679385,8923556679395),
    (9594259873219,9594259873229),
    (9582488958570,9582488958580)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(18012083763,18012083767),
    (940534548644,940534548688),
    (1000325106974,1000325107019)⟩,⟨(88835878933,88835878939),
    (1788433496594,1788433496653),
    (1709704882084,1709704882143)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000001001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001000011 :=
  adaptiveCornerCheck_split box_0010000001001000011 true check_00100000010010000110 check_00100000010010000111

private theorem check_001000000100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100100001 :=
  adaptiveCornerCheck_split box_001000000100100001 false check_0010000001001000010 check_0010000001001000011

private theorem check_00100000010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010010000 :=
  adaptiveCornerCheck_split box_00100000010010000 false check_001000000100100000 check_001000000100100001

private def box_00100000010010001 : RayRectangle := box_0010000001001000.half true true

private theorem check_00100000010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010010001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000010010001) (main:=1) ![⟨(8968120748267,8968120748277),
    (9629511313651,9629511313660),
    (9582488958570,9582488958580)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(73146957020,73146957025),
    (1749383462102,1749383462160),
    (1500487660462,1500487660517)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001000 :=
  adaptiveCornerCheck_split box_0010000001001000 true check_00100000010010000 check_00100000010010001

private def box_0010000001001001 : RayRectangle := box_001000000100100.half false true

private def box_00100000010010010 : RayRectangle := box_0010000001001001.half false false

private def box_001000000100100100 : RayRectangle := box_00100000010010010.half true false

private def pw449 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (667945/33554432:ℚ) (20135583670,20135583674) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (33541847/33554432:ℚ) (9994056056490,9994056056493) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (31207721/33554432:ℚ) (8914417278005,8914417278015) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (1691351/33554432:ℚ) (87798189996,87798190002) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw379,pw449,![pw450,pw451,pw452,pw453]⟩

private def pw454 := cornerPower qLo qHi (237/256:ℚ) (8849465476287,8849465476298) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (38831/2097152:ℚ) (17952692872,17952692876) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (2091089/2097152:ℚ) (9954216486638,9954216486641) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1947567/2097152:ℚ) (8893306595175,8893306595185) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (116817/2097152:ℚ) (102863360987,102863360993) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw454,pw68,![pw455,pw456,pw457,pw458]⟩

private def pw459 := cornerPower qLo qHi (89717/4194304:ℚ) (22565924698,22565924702) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (4186507/4194304:ℚ) (9970552368706,9970552368709) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (3890805/4194304:ℚ) (8877646073571,8877646073581) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (221579/4194304:ℚ) (94579011488,94579011494) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw454,pw449,![pw459,pw460,pw461,pw462]⟩

private def pw463 := cornerPower (2-qHi) (2-qLo) (256/237:ℚ) (10325242917873,10325242917884) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (-119/128:ℚ) (-237/256:ℚ) pw463.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-119/128:ℚ):ℝ) ((-237/256:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw463 (B:=(237/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw118.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100100100 : Fin 3 → ℚ := ![(19945/65536:ℚ), (5736613/16777216:ℚ), (-7187/2048:ℚ)]

private def mixed_001000000100100100 : ℚ := (-105/32:ℚ)

private def form_001000000100100100 : CornerBilinear := cornerBilinearOf 1 shift_001000000100100100 mixed_001000000100100100

private theorem check_001000000100100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100100100) (cross:=mixed_001000000100100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100100100) (ps:=profiles) box_001000000100100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_001000000100100101 : RayRectangle := box_00100000010010010.half true true

private def box_0010000001001001010 : RayRectangle := box_001000000100100101.half false false

private theorem check_0010000001001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001001001010) (main:=1) ![⟨(8893892841524,8893892841534),
    (9582488958570,9582488958580),
    (9570707776051,9570707776062)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(86143427828,86143427834),
    (1788433496594,1788433496653),
    (1669361864012,1669361864069)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001001001011 : RayRectangle := box_001000000100100101.half false true

private def pw464 := cornerPower qLo qHi (475/512:ℚ) (8879074596922,8879074596932) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (692789/33554432:ℚ) (21335467934,21335467938) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (33517003/33554432:ℚ) (9982325969969,9982325969972) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (31167029/33554432:ℚ) (8896001365449,8896001365459) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (1732043/33554432:ℚ) (91169627843,91169627849) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw464,pw449,![pw465,pw466,pw467,pw468]⟩

private def pw469 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (790291/33554432:ℚ) (26286933198,26286933202) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (33550573/33554432:ℚ) (9998177240922,9998177240925) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (31133459/33554432:ℚ) (8880819228305,8880819228315) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (1634541/33554432:ℚ) (83170249965,83170249970) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw464,pw469,![pw470,pw471,pw472,pw473]⟩

private def pw474 := cornerPower qLo qHi (407797/16777216:ℚ) (27633333671,27633333675) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (16762635/16777216:ℚ) (9986228666897,9986228666900) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (15546613/16777216:ℚ) (8862636340661,8862636340671) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (837387/16777216:ℚ) (86438223206,86438223212) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw454,pw469,![pw474,pw475,pw476,pw477]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (-475/512:ℚ) (-237/256:ℚ) pw463.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-475/512:ℚ):ℝ) ((-237/256:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw463 (B:=(237/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw478 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap67Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw478.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw478 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001001001011 : Fin 3 → ℚ := ![(9601/32768:ℚ), (1391903/4194304:ℚ), (-100533/32768:ℚ)]

private def mixed_0010000001001001011 : ℚ := (-89/32:ℚ)

private def form_0010000001001001011 : CornerBilinear := cornerBilinearOf 1 shift_0010000001001001011 mixed_0010000001001001011

private theorem check_0010000001001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001001001011) (cross:=mixed_0010000001001001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001001001011) (ps:=profiles) box_0010000001001001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt96 pt94 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_001000000100100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100100101 :=
  adaptiveCornerCheck_split box_001000000100100101 false check_0010000001001001010 check_0010000001001001011

private theorem check_00100000010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010010010 :=
  adaptiveCornerCheck_split box_00100000010010010 true check_001000000100100100 check_001000000100100101

private def box_00100000010010011 : RayRectangle := box_0010000001001001.half false true

private def pw479 := cornerPower qLo qHi (108307/4194304:ℚ) (30414045729,30414045734) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (4184301/4194304:ℚ) (9962226588255,9962226588258) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (3876627/4194304:ℚ) (8826427323516,8826427323527) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (219373/4194304:ℚ) (93090944588,93090944594) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw315,pw469,![pw479,pw480,pw481,pw482]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (-237/256:ℚ) (-59/64:ℚ) pw324.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-237/256:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw324 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw118.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000010010011 : Fin 3 → ℚ := ![(19027/65536:ℚ), (5521883/16777216:ℚ), (-407113/131072:ℚ)]

private def mixed_00100000010010011 : ℚ := (-1451/512:ℚ)

private def form_00100000010010011 : CornerBilinear := cornerBilinearOf 1 shift_00100000010010011 mixed_00100000010010011

private theorem check_00100000010010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000010010011) (cross:=mixed_00100000010010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000010010011) (ps:=profiles) box_00100000010010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt97 pt88 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw85] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private theorem check_0010000001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001001 :=
  adaptiveCornerCheck_split box_0010000001001001 false check_00100000010010010 check_00100000010010011

private theorem check_001000000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100100 :=
  adaptiveCornerCheck_split box_001000000100100 false check_0010000001001000 check_0010000001001001

private def box_001000000100101 : RayRectangle := box_00100000010010.half true true

private def box_0010000001001010 : RayRectangle := box_001000000100101.half false false

private theorem check_0010000001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001001010) (main:=1) ![⟨(8968120748267,8968120748277),
    (9629511313651,9629511313660),
    (9582488958570,9582488958580)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(58612799235,58612799240),
    (1669361864012,1669361864069),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001001011 : RayRectangle := box_001000000100101.half false true

private theorem check_0010000001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001001011) (main:=1) ![⟨(8849465476287,8849465476298),
    (9582488958570,9582488958580),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (1826887690105,1826887690165),
    (1500487660462,1500487660517)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100101 :=
  adaptiveCornerCheck_split box_001000000100101 false check_0010000001001010 check_0010000001001011

private theorem check_00100000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010010 :=
  adaptiveCornerCheck_split box_00100000010010 true check_001000000100100 check_001000000100101

private def box_00100000010011 : RayRectangle := box_0010000001001.half false true

private def box_001000000100110 : RayRectangle := box_00100000010011.half false false

private def box_0010000001001100 : RayRectangle := box_001000000100110.half true false

private def pw483 := cornerPower qLo qHi (117/128:ℚ) (8672578755516,8672578755527) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (770775/33554432:ℚ) (25265514936,25265514940) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (33307945/33554432:ℚ) (9883820884428,9883820884432) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (30917335/33554432:ℚ) (8783305868236,8783305868247) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (2112809/33554432:ℚ) (124920850339,124920850346) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw483,pw68,![pw484,pw485,pw486,pw487]⟩

private def pw488 := cornerPower qLo qHi (969139/33554432:ℚ) (36321691800,36321691804) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (33371725/33554432:ℚ) (9913834867459,9913834867462) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (30853555/33554432:ℚ) (8754604852339,8754604852350) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (1914445/33554432:ℚ) (106849143931,106849143937) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw483,pw469,![pw488,pw489,pw490,pw491]⟩

private def pw492 := cornerPower (2-qHi) (2-qLo) (128/117:ℚ) (10379978839242,10379978839255) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-117/128:ℚ) pw492.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-117/128:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw492 (B:=(117/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001001100 : Fin 3 → ℚ := ![(18117/65536:ℚ), (5307123/16777216:ℚ), (-373247/131072:ℚ)]

private def mixed_0010000001001100 : ℚ := (-2615/1024:ℚ)

private def form_0010000001001100 : CornerBilinear := cornerBilinearOf 1 shift_0010000001001100 mixed_0010000001001100

private theorem check_0010000001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001001100) (cross:=mixed_0010000001001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001001100) (ps:=profiles) box_0010000001001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw15,pw69] (by decide +kernel) (gx:=gap70Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_0010000001001101 : RayRectangle := box_001000000100110.half true true

private def pw493 := cornerPower qLo qHi (1066839/33554432:ℚ) (42294053780,42294053785) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (33536169/33554432:ℚ) (9991374742442,9991374742445) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (30951255/33554432:ℚ) (8798583994894,8798583994905) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (1554601/33554432:ℚ) (76816139087,76816139093) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw315,pw95,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower qLo qHi (9153/262144:ℚ) (49062191932,49062191936) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (261183/262144:ℚ) (9941958809198,9941958809202) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (240577/262144:ℚ) (8727771713918,8727771713929) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (13375/262144:ℚ) (89503154116,89503154122) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw483,pw95,![pw497,pw498,pw499,pw500]⟩

private def pw501 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw501.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw501 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001001101 : Fin 3 → ℚ := ![(34575/131072:ℚ), (5125263/16777216:ℚ), (-312627/131072:ℚ)]

private def mixed_0010000001001101 : ℚ := (-1031/512:ℚ)

private def form_0010000001001101 : CornerBilinear := cornerBilinearOf 1 shift_0010000001001101 mixed_0010000001001101

private theorem check_0010000001001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001001101) (cross:=mixed_0010000001001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001001101) (ps:=profiles) box_0010000001001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt101 pt100 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw15,pw85] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private theorem check_001000000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100110 :=
  adaptiveCornerCheck_split box_001000000100110 true check_0010000001001100 check_0010000001001101

private def box_001000000100111 : RayRectangle := box_00100000010011.half false true

private def pw502 := cornerPower qLo qHi (1277279/33554432:ℚ) (56260371964,56260371969) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (33325729/33554432:ℚ) (9892186410932,9892186410936) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (30637407/33554432:ℚ) (8657596328269,8657596328281) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (1868449/33554432:ℚ) (102809023522,102809023528) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw329,pw95,![pw502,pw503,pw504,pw505]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (-117/128:ℚ) (-29/32:ℚ) pw338.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((-117/128:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw338 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap73Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw118.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100111 : Fin 3 → ℚ := ![(33685/131072:ℚ), (5012971/16777216:ℚ), (-624683/262144:ℚ)]

private def mixed_001000000100111 : ℚ := (-2077/1024:ℚ)

private def form_001000000100111 : CornerBilinear := cornerBilinearOf 1 shift_001000000100111 mixed_001000000100111

private theorem check_001000000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100111) (cross:=mixed_001000000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100111) (ps:=profiles) box_001000000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt102 pt89 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw15,pw69] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private theorem check_00100000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010011 :=
  adaptiveCornerCheck_split box_00100000010011 false check_001000000100110 check_001000000100111

private theorem check_0010000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001001 :=
  adaptiveCornerCheck_split box_0010000001001 false check_00100000010010 check_00100000010011

private theorem check_001000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100 :=
  adaptiveCornerCheck_split box_001000000100 true check_0010000001000 check_0010000001001

private def box_001000000101 : RayRectangle := box_00100000010.half false true

private def box_0010000001010 : RayRectangle := box_001000000101.half true false

private def pw506 := cornerPower qLo qHi (645065/16777216:ℚ) (57160174278,57160174283) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (16394295/16777216:ℚ) (9640672784097,9640672784102) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (15062985/16777216:ℚ) (8429653519555,8429653519568) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (1452087/16777216:ℚ) (206831721489,206831721498) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw41,pw68,![pw506,pw507,pw508,pw509]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw51.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := 4*(pw84.cert.values.hi)

private theorem gap75 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_uniform pw84 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001010 : Fin 3 → ℚ := ![(126481/524288:ℚ), (1188631/4194304:ℚ), (-352043/131072:ℚ)]

private def mixed_0010000001010 : ℚ := (-20007/8192:ℚ)

private def form_0010000001010 : CornerBilinear := cornerBilinearOf 1 shift_0010000001010 mixed_0010000001010

private theorem check_0010000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001010) (cross:=mixed_0010000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001010) (ps:=profiles) box_0010000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt89 pt38 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw15,pw52] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_0010000001011 : RayRectangle := box_001000000101.half true true

private def pw510 := cornerPower qLo qHi (1708069/33554432:ℚ) (89177643797,89177643803) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (32894939/33554432:ℚ) (9690280430159,9690280430164) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (30019621/33554432:ℚ) (8382537105828,8382537105841) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (2486235/33554432:ℚ) (161682550953,161682550960) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw41,pw95,![pw510,pw511,pw512,pw513]⟩

private def shift_0010000001011 : Fin 3 → ℚ := ![(59725/262144:ℚ), (4569561/16777216:ℚ), (-519123/262144:ℚ)]

private def mixed_0010000001011 : ℚ := (-811/512:ℚ)

private def form_0010000001011 : CornerBilinear := cornerBilinearOf 1 shift_0010000001011 mixed_0010000001011

private theorem check_0010000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001011) (cross:=mixed_0010000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001011) (ps:=profiles) box_0010000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw15,pw69] (by decide +kernel) (gx:=gap74Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private theorem check_001000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000101 :=
  adaptiveCornerCheck_split box_001000000101 true check_0010000001010 check_0010000001011

private theorem check_00100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_split box_00100000010 false check_001000000100 check_001000000101

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private def box_001000000110 : RayRectangle := box_00100000011.half false false

private def box_0010000001100 : RayRectangle := box_001000000110.half false false

private theorem check_0010000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001100) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001101 : RayRectangle := box_001000000110.half false true

private def box_00100000011010 : RayRectangle := box_0010000001101.half true false

private def box_001000000110100 : RayRectangle := box_00100000011010.half false false

private theorem check_001000000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000110100 :=
  adaptiveCornerCheck_omitted (r:=box_001000000110100) (main:=1) ![⟨(8731394494868,8731394494879),
    (9535302314482,9535302314493),
    (9487949407744,9487949407756)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(68170788409,68170788415),
    (1826887690105,1826887690165),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000110101 : RayRectangle := box_00100000011010.half false true

private def box_0010000001101010 : RayRectangle := box_001000000110101.half true false

private def pw514 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (344329/8388608:ℚ) (63402541498,63402541504) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (8371959/8388608:ℚ) (9968561269738,9968561269741) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (7684361/8388608:ℚ) (8702443942706,8702443942717) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (376567/8388608:ℚ) (73065444558,73065444563) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw483,pw514,![pw515,pw516,pw517,pw518]⟩

private def pw519 := cornerPower qLo qHi (1484549/33554432:ℚ) (71402684887,71402684893) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (33380603/33554432:ℚ) (9918015393630,9918015393634) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (30582533/33554432:ℚ) (8633032089357,8633032089368) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (1661179/33554432:ℚ) (85328756374,85328756379) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw329,pw514,![pw519,pw520,pw521,pw522]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw109.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001101010 : Fin 3 → ℚ := ![(31529/131072:ℚ), (4782029/16777216:ℚ), (-127303/65536:ℚ)]

private def mixed_0010000001101010 : ℚ := (-769/512:ℚ)

private def form_0010000001101010 : CornerBilinear := cornerBilinearOf 1 shift_0010000001101010 mixed_0010000001101010

private theorem check_0010000001101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001101010) (cross:=mixed_0010000001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001101010) (ps:=profiles) box_0010000001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt106 pt103 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw15,pw85] (by decide +kernel) (gx:=gap72Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_0010000001101011 : RayRectangle := box_001000000110101.half true true

private theorem check_0010000001101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001101011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001101011) (main:=1) ![⟨(8613909862781,8613909862792),
    (9487949407744,9487949407756),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(78251337374,78251337380),
    (1826887690105,1826887690165),
    (1500487660462,1500487660517)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000110101 :=
  adaptiveCornerCheck_split box_001000000110101 true check_0010000001101010 check_0010000001101011

private theorem check_00100000011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000011010 :=
  adaptiveCornerCheck_split box_00100000011010 false check_001000000110100 check_001000000110101

private def box_00100000011011 : RayRectangle := box_0010000001101.half true true

private theorem check_00100000011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000011011 :=
  adaptiveCornerCheck_omitted (r:=box_00100000011011) (main:=1) ![⟨(8672578755516,8672578755527),
    (9535302314482,9535302314493),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (1669361864012,1669361864069),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001101 :=
  adaptiveCornerCheck_split box_0010000001101 true check_00100000011010 check_00100000011011

private theorem check_001000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000110 :=
  adaptiveCornerCheck_split box_001000000110 false check_0010000001100 check_0010000001101

private def box_001000000111 : RayRectangle := box_00100000011.half false true

private def box_0010000001110 : RayRectangle := box_001000000111.half false false

private def box_00100000011100 : RayRectangle := box_0010000001110.half true false

private def pw523 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (1694317/33554432:ℚ) (88042344419,88042344425) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (33432979/33554432:ℚ) (9942691755870,9942691755873) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (30530157/33554432:ℚ) (8609610111046,8609610111058) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (1451411/33554432:ℚ) (68893043245,68893043251) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw329,pw523,![pw524,pw525,pw526,pw527]⟩

private def pw528 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (745599/16777216:ℚ) (71910216989,71910216995) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (16555905/16777216:ℚ) (9791733129938,9791733129942) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (15163519/16777216:ℚ) (8518999868668,8518999868680) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (1089409/16777216:ℚ) (131162947060,131162947067) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw528,pw95,![pw529,pw530,pw531,pw532]⟩

private def pw533 := cornerPower qLo qHi (1913293/33554432:ℚ) (106747255899,106747255905) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (33214003/33554432:ℚ) (9839674282903,9839674282907) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (30224845/33554432:ℚ) (8473546056194,8473546056206) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (1756723/33554432:ℚ) (93237188798,93237188804) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw528,pw523,![pw533,pw534,pw535,pw536]⟩

private def pw537 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-57/64:ℚ) pw537.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw537 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap78Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw109.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000011100 : Fin 3 → ℚ := ![(58339/262144:ℚ), (4513323/16777216:ℚ), (-56025/32768:ℚ)]

private def mixed_00100000011100 : ℚ := (-5057/4096:ℚ)

private def form_00100000011100 : CornerBilinear := cornerBilinearOf 1 shift_00100000011100 mixed_00100000011100

private theorem check_00100000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000011100) (cross:=mixed_00100000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000011100) (ps:=profiles) box_00100000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt108 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw35,pw15,pw69] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_00100000011101 : RayRectangle := box_0010000001110.half true true

private def box_001000000111010 : RayRectangle := box_00100000011101.half false false

private theorem check_001000000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000111010 :=
  adaptiveCornerCheck_omitted (r:=box_001000000111010) (main:=1) ![⟨(8497013663742,8497013663754),
    (9440428223900,9440428223913),
    (9392736706477,9392736706490)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(68170788409,68170788415),
    (1826887690105,1826887690165),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000111011 : RayRectangle := box_00100000011101.half false true

private def pw538 := cornerPower qLo qHi (115/128:ℚ) (8438786884725,8438786884738) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (1803503/33554432:ℚ) (97202910639,97202910645) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (33323793/33554432:ℚ) (9891275597139,9891275597143) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (30377199/33554432:ℚ) (8541343501758,8541343501770) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (1604369/33554432:ℚ) (80750123013,80750123018) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw538,pw523,![pw539,pw540,pw541,pw542]⟩

private def pw543 := cornerPower qLo qHi (278897/4194304:ℚ) (136193595910,136193595917) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (4177551/4194304:ℚ) (9936767006936,9936767006940) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (3785073/4194304:ℚ) (8498326746622,8498326746634) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (147087/4194304:ℚ) (49401924285,49401924290) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw538,pw50,![pw543,pw544,pw545,pw546]⟩

private def pw547 := cornerPower qLo qHi (585711/8388608:ℚ) (147154319746,147154319753) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (8327185/8388608:ℚ) (9884194793652,9884194793656) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (7532527/8388608:ℚ) (8431488771148,8431488771161) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (331793/8388608:ℚ) (59783130860,59783130865) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw528,pw50,![pw547,pw548,pw549,pw550]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (-115/128:ℚ) (-57/64:ℚ) pw537.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((-115/128:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw537 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw551 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw551.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw551 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000111011 : Fin 3 → ℚ := ![(6729/32768:ℚ), (534849/2097152:ℚ), (-381499/262144:ℚ)]

private def mixed_001000000111011 : ℚ := (-939/1024:ℚ)

private def form_001000000111011 : CornerBilinear := cornerBilinearOf 1 shift_001000000111011 mixed_001000000111011

private theorem check_001000000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000111011) (cross:=mixed_001000000111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000111011) (ps:=profiles) box_001000000111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt112 pt110 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw338,pw85] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private theorem check_00100000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000011101 :=
  adaptiveCornerCheck_split box_00100000011101 false check_001000000111010 check_001000000111011

private theorem check_0010000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001110 :=
  adaptiveCornerCheck_split box_0010000001110 true check_00100000011100 check_00100000011101

private def box_0010000001111 : RayRectangle := box_001000000111.half false true

private def pw552 := cornerPower qLo qHi (2567533/33554432:ℚ) (170141866961,170141866969) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (33084051/33554432:ℚ) (9778725656688,9778725656693) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (29830509/33554432:ℚ) (8298994748683,8298994748697) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (1626771/33554432:ℚ) (82544490309,82544490314) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw41,pw50,![pw552,pw553,pw554,pw555]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw51.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap82Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw109.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001111 : Fin 3 → ℚ := ![(53091/262144:ℚ), (4221643/16777216:ℚ), (-96623/65536:ℚ)]

private def mixed_0010000001111 : ℚ := (-3909/4096:ℚ)

private def form_0010000001111 : CornerBilinear := cornerBilinearOf 1 shift_0010000001111 mixed_0010000001111

private theorem check_0010000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001111) (cross:=mixed_0010000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001111) (ps:=profiles) box_0010000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt113 pt105 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw338,pw69] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private theorem check_001000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000111 :=
  adaptiveCornerCheck_split box_001000000111 false check_0010000001110 check_0010000001111

private theorem check_00100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_split box_00100000011 false check_001000000110 check_001000000111

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private def box_00100000100 : RayRectangle := box_0010000010.half false false

private theorem check_00100000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000100 :=
  adaptiveCornerCheck_omitted (r:=box_00100000100) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000101 : RayRectangle := box_0010000010.half false true

private theorem check_00100000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_omitted (r:=box_00100000101) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (0,0),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def box_00100000110 : RayRectangle := box_0010000011.half false false

private theorem check_00100000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_omitted (r:=box_00100000110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000111 : RayRectangle := box_0010000011.half false true

private def box_001000001110 : RayRectangle := box_00100000111.half true false

private theorem check_001000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001110 :=
  adaptiveCornerCheck_omitted (r:=box_001000001110) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001111 : RayRectangle := box_00100000111.half true true

private theorem check_001000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001111 :=
  adaptiveCornerCheck_omitted (r:=box_001000001111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_split box_00100000111 true check_001000001110 check_001000001111

private theorem check_0010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 false check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def pw556 := cornerPower qLo qHi (4415643/33554432:ℚ) (401823069105,401823069117) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (31235941/33554432:ℚ) (8927197009762,8927197009772) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (27484315/33554432:ℚ) (7288518588550,7288518588569) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (3972965/33554432:ℚ) (339874069421,339874069432) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw22,pw50,![pw556,pw557,pw558,pw559]⟩

private def gap83Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap83 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010 : Fin 3 → ℚ := ![(351703/2097152:ℚ), (3674977/16777216:ℚ), (-84593/65536:ℚ)]

private def mixed_001000010 : ℚ := (-102661/131072:ℚ)

private def form_001000010 : CornerBilinear := cornerBilinearOf 1 shift_001000010 mixed_001000010

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010) (cross:=mixed_001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010) (ps:=profiles) box_001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt114 pt40 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw35,pw338,pw100] (by decide +kernel) (gx:=gap25Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_001000011 : RayRectangle := box_00100001.half true true

private def pw560 := cornerPower qLo qHi (2171871/16777216:ℚ) (391502186501,391502186512) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (16702497/16777216:ℚ) (9929504122853,9929504122856) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (14754783/16777216:ℚ) (8157922724958,8157922724972) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (74719/16777216:ℚ) (1876270075,1876270078) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw41,pw31,![pw560,pw561,pw562,pw563]⟩

private def pw564 := cornerPower qLo qHi (6245517/33554432:ℚ) (696128971952,696128971968) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (31503219/33554432:ℚ) (9048571381718,9048571381728) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (27217037/33554432:ℚ) (7176497999030,7176497999049) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (2143091/33554432:ℚ) (127770499702,127770499709) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw564,pw565,pw566,pw567]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw85.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000011 : Fin 3 → ℚ := ![(302707/2097152:ℚ), (3424777/16777216:ℚ), (-137911/131072:ℚ)]

private def mixed_001000011 : ℚ := (-53665/131072:ℚ)

private def form_001000011 : CornerBilinear := cornerBilinearOf 1 shift_001000011 mixed_001000011

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000011) (cross:=mixed_001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000011) (ps:=profiles) box_001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt116 pt115 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw35,pw338,pw52] (by decide +kernel) (gx:=gap25Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half false false

private def pw568 := cornerPower qLo qHi (3249869/33554432:ℚ) (247190526339,247190526348) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (34498867/33554432:ℚ) (10449767529865,10449767529872) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (32609997/33554432:ℚ) (9557577747887,9557577747893) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw568,pw569,pw570,pw568]⟩

private def pw571 := cornerPower qLo qHi (3459659/16777216:ℚ) (818865266120,818865266137) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (17511861/16777216:ℚ) (10702862958262,10702862958269) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (16042571/16777216:ℚ) (9314915866691,9314915866698) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw571,pw572,pw573,pw571]⟩

private def pw574 := cornerPower qLo qHi (3705479/33554432:ℚ) (304327087627,304327087637) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (34043257/33554432:ℚ) (10231881109211,10231881109216) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (32017031/33554432:ℚ) (9283594449154,9283594449162) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (2656903/33554432:ℚ) (179623521220,179623521228) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw59,pw31,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (3697641/16777216:ℚ) (909922309124,909922309142) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (17273879/16777216:ℚ) (10473249236069,10473249236075) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (15756265/16777216:ℚ) (9052810523499,9052810523508) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (3173353/16777216:ℚ) (714089627856,714089627872) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw578,pw579,pw580,pw581]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw52.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw582 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_0010001000 : Fin 3 → ℚ := ![(11129/65536:ℚ), (817151/4194304:ℚ), (-2223625/2097152:ℚ)]

private def mixed_0010001000 : ℚ := (-10177/32768:ℚ)

private def form_0010001000 : CornerBilinear := cornerBilinearOf 1 shift_0010001000 mixed_0010001000

private theorem check_0010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001000) (cross:=mixed_0010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001000) (ps:=profiles) box_0010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw36,pw35,pw582] (by decide +kernel) (gx:=gap5Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_0010001001 : RayRectangle := box_001000100.half false true

private theorem check_0010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(446386514298,446386514310),
    (1975308641971,1975308642033),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 false check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def box_0010001010 : RayRectangle := box_001000101.half true false

private theorem check_0010001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010001010) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001011 : RayRectangle := box_001000101.half true true

private theorem check_0010001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001011 :=
  adaptiveCornerCheck_omitted (r:=box_0010001011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_split box_001000101 true check_0010001010 check_0010001011

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def box_001000110 : RayRectangle := box_00100011.half false false

private def box_0010001100 : RayRectangle := box_001000110.half false false

private theorem check_0010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_omitted (r:=box_0010001100) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001101 : RayRectangle := box_001000110.half false true

private def box_00100011010 : RayRectangle := box_0010001101.half true false

private theorem check_00100011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011010 :=
  adaptiveCornerCheck_omitted (r:=box_00100011010) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(13717421123,13717421127),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100011011 : RayRectangle := box_0010001101.half true true

private theorem check_00100011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011011) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (0,0),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001101 :=
  adaptiveCornerCheck_split box_0010001101 true check_00100011010 check_00100011011

private theorem check_001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000110 :=
  adaptiveCornerCheck_split box_001000110 false check_0010001100 check_0010001101

private def box_001000111 : RayRectangle := box_00100011.half false true

private def pw583 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (41313/262144:ℚ) (534738910588,534738910602) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (253599/262144:ℚ) (9488304399038,9488304399044) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (221537/262144:ℚ) (7658598513278,7658598513294) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (7839/262144:ℚ) (38377310527,38377310532) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw583,pw31,![pw584,pw585,pw586,pw587]⟩

private def pw588 := cornerPower qLo qHi (1124271/4194304:ℚ) (1240897875968,1240897875989) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (4118609/4194304:ℚ) (9715473958461,9715473958466) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (3483567/4194304:ℚ) (7450670902448,7450670902466) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (337839/4194304:ℚ) (184556811912,184556811920) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw583,pw13,![pw588,pw589,pw590,pw591]⟩

private def pw592 := cornerPower qLo qHi (9980719/33554432:ℚ) (1463449250873,1463449250895) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (31962321/33554432:ℚ) (9258463803288,9258463803296) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (26757935/33554432:ℚ) (6985579990685,6985579990705) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (1592111/33554432:ℚ) (79774448596,79774448601) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw592,pw593,pw594,pw595]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(120221/1048576:ℚ), (3126641/16777216:ℚ), (-993613/1048576:ℚ)]

private def mixed_001000111 : ℚ := (-14549/65536:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 1 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt123 pt117 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw35,pw51,pw69] (by decide +kernel) (gx:=gap86Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def pw596 := cornerPower qLo qHi (453493/1048576:ℚ) (2648665836854,2648665836881) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (1119371/1048576:ℚ) (11091031652216,11091031652227) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (977781/1048576:ℚ) (8951240013426,8951240013436) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw596,pw597,pw598,pw596]⟩

private def pw599 := cornerPower qLo qHi (7873377/33554432:ℚ) (1004905656376,1004905656395) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (34069663/33554432:ℚ) (10244462959035,10244462959039) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (30942049/33554432:ℚ) (8794436491990,8794436492001) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (5776225/33554432:ℚ) (615064946602,615064946616) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw86,pw13,![pw599,pw600,pw601,pw602]⟩

private def pw603 := cornerPower qLo qHi (15502107/33554432:ℚ) (2940819062918,2940819062945) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (34829541/33554432:ℚ) (10608964593558,10608964593565) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (30182171/33554432:ℚ) (8454591918014,8454591918026) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (13404955/33554432:ℚ) (2335699463295,2335699463320) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw86,pw3,![pw603,pw604,pw605,pw606]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap88Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw607 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_00100100 : Fin 3 → ℚ := ![(130789/1048576:ℚ), (691441/4194304:ℚ), (-1989253/2097152:ℚ)]

private def mixed_00100100 : ℚ := (-2267/16384:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 1 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw17,pw16,pw607] (by decide +kernel) (gx:=gap87Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private theorem check_001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_omitted (r:=box_001001010) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half false false

private theorem check_00100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (1975308641971,1975308642033),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100111 : RayRectangle := box_0010011.half false true

private def box_001001110 : RayRectangle := box_00100111.half true false

private theorem check_001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001110 :=
  adaptiveCornerCheck_omitted (r:=box_001001110) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001111 : RayRectangle := box_00100111.half true true

private theorem check_001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001111 :=
  adaptiveCornerCheck_omitted (r:=box_001001111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_split box_00100111 true check_001001110 check_001001111

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw608 := cornerPower qLo qHi (6999765/16777216:ℚ) (2502018317912,2502018317939) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (13971755/16777216:ℚ) (7482465429185,7482465429203) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (11194069/16777216:ℚ) (5265886599458,5265886599483) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (1388843/16777216:ℚ) (192736865236,192736865245) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw608,pw609,pw610,pw611]⟩

private def gap89Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap89 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw612 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(168733/4194304:ℚ), (1035479/8388608:ℚ), (-1568295/2097152:ℚ)]

private def mixed_001010 : ℚ := (845/131072:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt124 pt41 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw607,pw16,pw612,pw54] (by decide +kernel) (gx:=gap27Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw613 := cornerPower qLo qHi (8807821/16777216:ℚ) (3601189704757,3601189704784) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (16358003/16777216:ℚ) (9606869170937,9606869170942) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (13002125/16777216:ℚ) (6676299952152,6676299952174) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (4613517/16777216:ℚ) (1292203487603,1292203487623) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw613,pw614,pw615,pw616]⟩

private def pw617 := cornerPower qLo qHi (5436693/8388608:ℚ) (5028798624943,5028798624969) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (7146219/8388608:ℚ) (7756487335871,7756487335887) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (1242389/8388608:ℚ) (484597203140,484597203153) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw617,pw618,pw617,pw619]⟩

private def pw620 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw621 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(71953/1048576:ℚ), (338993/2097152:ℚ), (-472197/524288:ℚ)]

private def mixed_001011 : ℚ := (-112319/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 1 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt129 pt128 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw620,pw35,pw621,pw205] (by decide +kernel) (gx:=gap27Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def pw622 := cornerPower qLo qHi (5564307/8388608:ℚ) (5217167263313,5217167263339) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (9115757/8388608:ℚ) (11408318739555,11408318739568) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (7661459/8388608:ℚ) (8661371835582,8661371835593) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw622,pw623,pw624,pw622]⟩

private def pw625 := cornerPower qLo qHi (8248633/16777216:ℚ) (3245607272007,3245607272034) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (16917191/16777216:ℚ) (10132558272986,10132558272990) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (14540089/16777216:ℚ) (7970583088856,7970583088871) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (6151481/16777216:ℚ) (2038769409753,2038769409778) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw625,pw626,pw627,pw628]⟩

private def pw629 := cornerPower qLo qHi (12141803/16777216:ℚ) (5989810392255,5989810392278) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (17218325/16777216:ℚ) (10419913658500,10419913658506) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (14238955/16777216:ℚ) (7710533931680,7710533931696) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (10044651/16777216:ℚ) (4435004444527,4435004444554) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw41,pw22,![pw629,pw630,pw631,pw632]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw633 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_0011000 : Fin 3 → ℚ := ![(96719/1048576:ℚ), (315829/2097152:ℚ), (-969563/1048576:ℚ)]

private def mixed_0011000 : ℚ := (-5111/65536:ℚ)

private def form_0011000 : CornerBilinear := cornerBilinearOf 1 shift_0011000 mixed_0011000

private theorem check_0011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000) (cross:=mixed_0011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000) (ps:=profiles) box_0011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw17,pw15,pw633] (by decide +kernel) (gx:=gap3Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_0011001 : RayRectangle := box_001100.half true true

private def pw634 := cornerPower qLo qHi (7521533/8388608:ℚ) (8411992443211,8411992443223) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (9255683/8388608:ℚ) (11687115449852,11687115449867) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw634,pw635,pw634,pw634]⟩

private def pw636 := cornerPower qLo qHi (32142419/33554432:ℚ) (9341285304214,9341285304222) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (34966445/33554432:ℚ) (10675134284719,10675134284727) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (27948115/33554432:ℚ) (7484419918587,7484419918605) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw636,pw637,pw638,pw638]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw639 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_0011001 : Fin 3 → ℚ := ![(160501/2097152:ℚ), (628373/4194304:ℚ), (-242117/262144:ℚ)]

private def mixed_0011001 : ℚ := (-29909/524288:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 1 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt134 pt133 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw639,pw15,pw338] (by decide +kernel) (gx:=gap3Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private theorem check_0011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_omitted (r:=box_0011010) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private theorem check_0011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_omitted (r:=box_0011100) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private theorem check_0011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_omitted (r:=box_0011101) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def pw640 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (19670849/33554432:ℚ) (4289480913310,4289480913337) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (30660799/33554432:ℚ) (8668075540491,8668075540502) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (23865153/33554432:ℚ) (5827043559080,5827043559104) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (7087937/33554432:ℚ) (850718158157,850718158174) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw640,pw3,![pw641,pw642,pw643,pw644]⟩

private def pw645 := cornerPower qLo qHi (2200483/2097152:ℚ) (10792122570444,10792122570453) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (1993821/2097152:ℚ) (9230388704749,9230388704757) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (1414051/2097152:ℚ) (5354391887695,5354391887720) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw640,pw0,![pw645,pw646,pw647,pw647]⟩

private def pw648 := cornerPower qLo qHi (18657917/16777216:ℚ) (11834102814404,11834102814420) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (14896515/16777216:ℚ) (8282474668017,8282474668031) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (10269309/16777216:ℚ) (4593246952701,4593246952728) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw648,pw649,pw650,pw650]⟩

private def gap92Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap93Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111 : Fin 3 → ℚ := ![(13353/524288:ℚ), (1212273/8388608:ℚ), (-3654593/4194304:ℚ)]

private def mixed_001111 : ℚ := (-32183/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 1 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt137 pt130 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw639,pw16,pw211,pw633] (by decide +kernel) (gx:=gap92Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw651 := cornerPower qLo qHi (7344395/16777216:ℚ) (2700055678633,2700055678660) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (9432821/16777216:ℚ) (4014535178957,4014535178985) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (24121611/16777216:ℚ) (17779807407500,17779807407572) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw175,pw0,![pw651,pw651,pw652,pw653]⟩

private def pw654 := cornerPower qLo qHi (14804259/33554432:ℚ) (2733774112847,2733774112873) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (18750173/33554432:ℚ) (3975660281092,3975660281120) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw175,pw175,![pw654,pw655,pw654,pw655]⟩

private def gap94Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap94 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw656 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(239465/8388608:ℚ), (1972957/16777216:ℚ), (-12715833/16777216:ℚ)]

private def mixed_010 : ℚ := (-562285/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt41 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw633,pw621,pw612,pw656] (by decide +kernel) (gx:=gap28Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw657 := cornerPower qLo qHi (10762353/33554432:ℚ) (1649217385038,1649217385061) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (22792079/33554432:ℚ) (5417267332456,5417267332482) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (19150961/33554432:ℚ) (4111190598272,4111190598300) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (14403471/33554432:ℚ) (2617403309982,2617403310008) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw13,pw175,![pw657,pw658,pw659,pw660]⟩

private def pw661 := cornerPower qLo qHi (25882013/33554432:ℚ) (6626627535416,6626627535438) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (24449635/33554432:ℚ) (6054848758356,6054848758380) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (17493405/33554432:ℚ) (3561663417236,3561663417264) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (716189/33554432:ℚ) (22488883370,22488883374) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw661,pw662,pw663,pw664]⟩

private def gap95Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap95 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw665 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(87067/4194304:ℚ), (953813/8388608:ℚ), (-422441/524288:ℚ)]

private def mixed_01100 : ℚ := (-7001/524288:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt130 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw665,pw51,pw211,pw607] (by decide +kernel) (gx:=gap2Cap) (gy:=gap95Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw666 := cornerPower qLo qHi (41594869/33554432:ℚ) (14055973977872,14055973977907) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (25513995/33554432:ℚ) (6477907643206,6477907643228) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (16429045/33554432:ℚ) (3224360391906,3224360391933) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw666,pw667,pw668,pw668]⟩

private def pw669 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw670 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_01101 : Fin 3 → ℚ := ![(202857/4194304:ℚ), (654153/4194304:ℚ), (-3734021/4194304:ℚ)]

private def mixed_01101 : ℚ := (-71897/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 1 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt138 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw669,pw338,pw620,pw670] (by decide +kernel) (gx:=gap2Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw671 := cornerPower qLo qHi (2873193/2097152:ℚ) (16470988894298,16470988894356) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (1321111/2097152:ℚ) (4807429501967,4807429501994) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (776041/2097152:ℚ) (2068711749368,2068711749393) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw175,pw0,![pw671,pw672,pw673,pw673]⟩

private def gap96Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap96 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap97Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap97 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw674 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw675 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(76199/2097152:ℚ), (1972957/16777216:ℚ), (-14389613/16777216:ℚ)]

private def mixed_0111 : ℚ := (-334313/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt143 pt140 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw674,pw665,pw37,pw675] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw676 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw676,pw676,pw676,pw677]⟩

private def pw678 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw678,pw679,pw679,pw679]⟩

private def gap98Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap98 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw680 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_1 : Fin 3 → ℚ := ![(-339693/8388608:ℚ), (1136067/16777216:ℚ), (-13552723/16777216:ℚ)]

private def mixed_1 : ℚ := (-2741807/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw680,pw620,pw675,pw680] (by decide +kernel) (gx:=gap97Cap) (gy:=gap98Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)], ![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)], ![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)], ![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10101001Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)], ![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)], ![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)], ![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101001Ray1.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

