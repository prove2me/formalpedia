-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:11:02.459813+00:00
-- url     : https://prove2.me/submissions/19e5b3cf-4215-4b48-8b46-9968e77354f6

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

namespace HlawkaSeamThinStrip100101Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)]⟩,
  ⟨![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)]⟩,
  ⟨![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)],![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)],![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)],![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)],![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]⟩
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

private def box_000000 : RayRectangle := box_00000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3143915/4194304:ℚ) (6332569385475,6332569385498) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4196117/4194304:ℚ) (10006851912214,10006851912217) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4192491/4194304:ℚ) (9993149820081,9993149820084) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3263527/4194304:ℚ) (6718655382674,6718655382695) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4076505/4194304:ℚ) (9558526805105,9558526805111) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4312103/4194304:ℚ) (10448786727211,10448786727217) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (22098219/33554432:ℚ) (5158215735935,5158215735961) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28233429/33554432:ℚ) (7605881990968,7605881990985) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (30486827/33554432:ℚ) (8590251161984,8590251161996) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_000000 : Fin 3 → ℚ := ![(26320183/16777216:ℚ), (4019217/4194304:ℚ), (3062321/4194304:ℚ)]

private def mixed_000000 : ℚ := (479669/524288:ℚ)

private def form_000000 : CornerBilinear := cornerBilinearOf 0 shift_000000 mixed_000000

private theorem check_000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000) (cross:=mixed_000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000) (ps:=profiles) box_000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_000001 : RayRectangle := box_00000.half false true

private def pw19 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (5531333/8388608:ℚ) (5168250209391,5168250209417) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7051579/8388608:ℚ) (7594308603166,7594308603183) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9725637/8388608:ℚ) (12641517732154,12641517732177) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (18123053/33554432:ℚ) (3766978660635,3766978660663) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (23819987/33554432:ℚ) (5809574314053,5809574314077) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (26511661/33554432:ℚ) (6883951548962,6883951548983) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (34900269/33554432:ℚ) (10643130536659,10643130536667) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_000001 : Fin 3 → ℚ := ![(468419/524288:ℚ), (60573/1048576:ℚ), (207461/4194304:ℚ)]

private def mixed_000001 : ℚ := (3859/524288:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 0 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw17,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half true true

private def box_000010 : RayRectangle := box_00001.half false false

private def pw31 := cornerPower qLo qHi (19716555/33554432:ℚ) (4305288617120,4305288617147) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (30615093/33554432:ℚ) (8647604402167,8647604402178) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (36493771/33554432:ℚ) (11423567734594,11423567734607) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (8369873/16777216:ℚ) (3321541599646,3321541599674) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (12601647/16777216:ℚ) (6353322660458,6353322660481) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (16758481/16777216:ℚ) (9982306616035,9982306616038) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (12564177/16777216:ℚ) (6323407022141,6323407022164) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_000010 : Fin 3 → ℚ := ![(14327341/16777216:ℚ), (1370079/4194304:ℚ), (-935293/4194304:ℚ)]

private def mixed_000010 : ℚ := (19073/262144:ℚ)

private def form_000010 : CornerBilinear := cornerBilinearOf 0 shift_000010 mixed_000010

private theorem check_000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000010) (cross:=mixed_000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000010) (ps:=profiles) box_000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw18,pw38,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_000011 : RayRectangle := box_00001.half false true

private def box_0000110 : RayRectangle := box_000011.half true false

private def pw39 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (20031227/33554432:ℚ) (4414700990988,4414700991015) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (26106117/33554432:ℚ) (6717799278950,6717799278971) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (32614139/33554432:ℚ) (9559501912840,9559501912846) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (28419835/33554432:ℚ) (7685626705699,7685626705716) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw39,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (16137963/33554432:ℚ) (3134285523628,3134285523655) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (21610773/33554432:ℚ) (4979044583677,4979044583703) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (28720875/33554432:ℚ) (7815058924782,7815058924798) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (32915179/33554432:ℚ) (9699732238406,9699732238411) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw19,pw39,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw49.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0000110 : Fin 3 → ℚ := ![(16022221/16777216:ℚ), (355275/2097152:ℚ), (137933/1048576:ℚ)]

private def mixed_0000110 : ℚ := (40951/262144:ℚ)

private def form_0000110 : CornerBilinear := cornerBilinearOf 0 shift_0000110 mixed_0000110

private theorem check_0000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000110) (cross:=mixed_0000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000110) (ps:=profiles) box_0000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw51,pw17,pw52] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0000111 : RayRectangle := box_000011.half true true

private def pw53 := cornerPower qLo qHi (14164613/33554432:ℚ) (2548941907905,2548941907931) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (19389819/33554432:ℚ) (4192757601550,4192757601578) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (30941829/33554432:ℚ) (8794337386043,8794337386054) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw53,pw54,pw55,pw55]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw27.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000111 : Fin 3 → ℚ := ![(28443211/16777216:ℚ), (6891695/4194304:ℚ), (21563/16384:ℚ)]

private def mixed_0000111 : ℚ := (1318131/524288:ℚ)

private def form_0000111 : CornerBilinear := cornerBilinearOf 0 shift_0000111 mixed_0000111

private theorem check_0000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000111) (cross:=mixed_0000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000111) (ps:=profiles) box_0000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt7 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw28,pw17,pw17] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011 :=
  adaptiveCornerCheck_split box_000011 true check_0000110 check_0000111

private theorem check_00001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_split box_00001 false check_000010 check_000011

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 true check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw56 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (18174649/33554432:ℚ) (3783990769944,3783990769972) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (23768391/33554432:ℚ) (5789641780439,5789641780463) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (43340473/33554432:ℚ) (15002328957729,15002328957773) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw56,pw0,![pw57,pw58,pw57,pw59]⟩

private def pw60 := cornerPower qLo qHi (5129567/16777216:ℚ) (1528678592255,1528678592277) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (7453345/16777216:ℚ) (2763814360293,2763814360320) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (13518175/16777216:ℚ) (7101132469979,7101132469999) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (17712479/16777216:ℚ) (10897850570124,10897850570133) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw56,pw19,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw64.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw27.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_00010 : Fin 3 → ℚ := ![(953785/1048576:ℚ), (334029/4194304:ℚ), (518297/8388608:ℚ)]

private def mixed_00010 : ℚ := (11301/524288:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw51,pw29,pw65] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw66 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw67,pw68,pw67,pw69]⟩

private def pw70 := cornerPower qLo qHi (6428425/33554432:ℚ) (728717324402,728717324418) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (10348791/33554432:ℚ) (1549906930986,1549906931008) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (23205641/33554432:ℚ) (5573887960921,5573887960946) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (39982857/33554432:ℚ) (13202421008713,13202421008740) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw66,pw19,![pw70,pw71,pw72,pw73]⟩

private def gap6Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_00011 : Fin 3 → ℚ := ![(15372723/16777216:ℚ), (27887/262144:ℚ), (277845/4194304:ℚ)]

private def mixed_00011 : ℚ := (82597/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw75,pw76,pw77] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def pw78 := cornerPower qLo qHi (14951237/33554432:ℚ) (2776916564814,2776916564841) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (26991803/33554432:ℚ) (7082596828628,7082596828647) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (40117061/33554432:ℚ) (13272726647218,13272726647247) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw56,![pw78,pw79,pw80,pw78]⟩

private def pw81 := cornerPower qLo qHi (11762871/33554432:ℚ) (1898747117934,1898747117959) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (21791561/33554432:ℚ) (5045224225635,5045224225661) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (36928695/33554432:ℚ) (11640100740158,11640100740173) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (20151479/33554432:ℚ) (4456780076169,4456780076197) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw56,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_001000 : Fin 3 → ℚ := ![(13363443/16777216:ℚ), (794381/4194304:ℚ), (-708621/2097152:ℚ)]

private def mixed_001000 : ℚ := (-211557/1048576:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 0 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt15 pt7 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw29,pw86,pw14] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def pw87 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (7059277/16777216:ℚ) (2535817633632,2535817633659) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (11815091/16777216:ℚ) (5736373658508,5736373658532) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (17545037/16777216:ℚ) (10735018156471,10735018156480) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (11253581/16777216:ℚ) (5310327345800,5310327345826) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw87,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (12142325/33554432:ℚ) (1996739515664,1996739515689) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (17217803/33554432:ℚ) (3473137660029,3473137660057) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33113845/33554432:ℚ) (9792686953087,9792686953092) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (28919541/33554432:ℚ) (7900911640812,7900911640828) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw19,pw87,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw96.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010 : Fin 3 → ℚ := ![(22493643/16777216:ℚ), (4014787/4194304:ℚ), (39771/65536:ℚ)]

private def mixed_0010010 : ℚ := (74863/65536:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 0 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt17 pt10 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw52,pw29] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0010011 : RayRectangle := box_001001.half true true

private def pw97 := cornerPower qLo qHi (4316819/16777216:ℚ) (1162989405552,1162989405572) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (8266093/16777216:ℚ) (3256502740945,3256502740973) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16899731/16777216:ℚ) (10115988256095,10115988256099) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (12705427/16777216:ℚ) (6436451153139,6436451153161) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw19,pw56,![pw97,pw98,pw99,pw100]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw64.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_0010011 : Fin 3 → ℚ := ![(3761499/8388608:ℚ), (-1240937/4194304:ℚ), (-3717543/2097152:ℚ)]

private def mixed_0010011 : ℚ := (-288251/131072:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw75,pw16,pw102] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw103 := cornerPower qLo qHi (13034745/33554432:ℚ) (2234288991931,2234288991956) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (24713991/33554432:ℚ) (6158938584299,6158938584323) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (42394873/33554432:ℚ) (14486859726692,14486859726732) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw103,pw104,pw105,pw103]⟩

private def pw106 := cornerPower qLo qHi (838183/4194304:ℚ) (779116406408,779116406424) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1783257/4194304:ℚ) (2577935642202,2577935642228) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (4508199/4194304:ℚ) (11211862293219,11211862293231) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2935335/4194304:ℚ) (5679724565069,5679724565093) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw110.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(15213543/16777216:ℚ), (2047645/8388608:ℚ), (9831/131072:ℚ)]

private def mixed_001010 : ℚ := (-5841/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw76,pw112,pw28] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw113 := cornerPower qLo qHi (11149753/33554432:ℚ) (1744294375793,1744294375817) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (22404679/33554432:ℚ) (5272054368585,5272054368611) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (44704185/33554432:ℚ) (15757365813060,15757365813112) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw113,pw114,pw115,pw113]⟩

private def pw116 := cornerPower qLo qHi (4595853/33554432:ℚ) (428123544956,428123544968) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (12181363/33554432:ℚ) (2006923884546,2006923884571) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (38150285/33554432:ℚ) (12256270098633,12256270098653) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (21373069/33554432:ℚ) (4892521969271,4892521969297) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw19,pw66,![pw116,pw117,pw118,pw119]⟩

private def gap10Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(14819169/16777216:ℚ), (458677/2097152:ℚ), (-118539/1048576:ℚ)]

private def mixed_001011 : ℚ := (-224619/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw14,pw121,pw75] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def pw122 := cornerPower qLo qHi (4161543/16777216:ℚ) (1097387153766,1097387153786) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (6324217/16777216:ℚ) (2130249998416,2130249998441) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (14647303/16777216:ℚ) (8063936069083,8063936069098) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (16744455/16777216:ℚ) (9969067995220,9969067995224) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw56,pw87,![pw122,pw123,pw124,pw125]⟩

private def shift_0011000 : Fin 3 → ℚ := ![(15731639/16777216:ℚ), (633785/4194304:ℚ), (15459/131072:ℚ)]

private def mixed_0011000 : ℚ := (2695/16384:ℚ)

private def form_0011000 : CornerBilinear := cornerBilinearOf 0 shift_0011000 mixed_0011000

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000) (cross:=mixed_0011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000) (ps:=profiles) box_0011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt12 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw85,pw17,pw52] (by decide +kernel) (gx:=gap4Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def pw126 := cornerPower qLo qHi (10254255/33554432:ℚ) (1527526479795,1527526479817) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (14911569/33554432:ℚ) (2765248260838,2765248260864) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31225775/33554432:ℚ) (8922592448265,8922592448275) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw87,pw87,![pw126,pw127,pw128,pw128]⟩

private def pw129 := cornerPower qLo qHi (2067325/8388608:ℚ) (1086168484142,1086168484161) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (3175555/8388608:ℚ) (2144625451837,2144625451862) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (8358781/8388608:ℚ) (9943702830789,9943702830793) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (7310205/8388608:ℚ) (8040482209927,8040482209942) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw87,pw56,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_00110010 : Fin 3 → ℚ := ![(910187/524288:ℚ), (2390139/1048576:ℚ), (4683393/2097152:ℚ)]

private def mixed_00110010 : ℚ := (380933/65536:ℚ)

private def form_00110010 : CornerBilinear := cornerBilinearOf 0 shift_00110010 mixed_00110010

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010) (cross:=mixed_00110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010) (ps:=profiles) box_00110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw133,pw18,pw29] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00110011 : RayRectangle := box_0011001.half false true

private def pw134 := cornerPower qLo qHi (1602985/8388608:ℚ) (725757700804,725757700820) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2591319/8388608:ℚ) (1553821880766,1553821880789) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (7894441/8388608:ℚ) (9082531012755,9082531012764) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw56,pw56,![pw134,pw135,pw136,pw136]⟩

private def pw137 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_00110011 : Fin 3 → ℚ := ![(3986845/4194304:ℚ), (193705/1048576:ℚ), (41703/262144:ℚ)]

private def mixed_00110011 : ℚ := (73809/262144:ℚ)

private def form_00110011 : CornerBilinear := cornerBilinearOf 0 shift_00110011 mixed_00110011

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110011) (cross:=mixed_00110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110011) (ps:=profiles) box_00110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw111,pw17,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half false false

private def pw138 := cornerPower qLo qHi (8332139/33554432:ℚ) (1099279606850,1099279606869) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (12639381/33554432:ℚ) (2127833901269,2127833901294) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (25109355/33554432:ℚ) (6315831008119,6315831008141) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (37692267/33554432:ℚ) (12023872387042,12023872387060) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (1133773/8388608:ℚ) (419187174070,419187174082) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (2011955/8388608:ℚ) (1040422431597,1040422431616) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (7425229/8388608:ℚ) (8241924094561,8241924094575) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (8473805/8388608:ℚ) (10161450636247,10161450636251) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw56,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0011010 : Fin 3 → ℚ := ![(980535/1048576:ℚ), (270451/2097152:ℚ), (111851/1048576:ℚ)]

private def mixed_0011010 : ℚ := (50147/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw111,pw146,pw16] (by decide +kernel) (gx:=gap9Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half false true

private def pw147 := cornerPower qLo qHi (339025/4194304:ℚ) (185584755904,185584755912) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (709551/4194304:ℚ) (598304157366,598304157380) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3484753/4194304:ℚ) (7454691754887,7454691754905) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4533329/4194304:ℚ) (11311080894168,11311080894180) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw66,pw56,![pw147,pw148,pw149,pw150]⟩

private def shift_0011011 : Fin 3 → ℚ := ![(15773191/16777216:ℚ), (177541/1048576:ℚ), (478079/4194304:ℚ)]

private def mixed_0011011 : ℚ := (40411/262144:ℚ)

private def form_0011011 : CornerBilinear := cornerBilinearOf 0 shift_0011011 mixed_0011011

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011011) (cross:=mixed_0011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011011) (ps:=profiles) box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt14 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw120,pw15,pw86] (by decide +kernel) (gx:=gap10Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def box_00111000 : RayRectangle := box_0011100.half false false

private def pw151 := cornerPower qLo qHi (1259441/8388608:ℚ) (495181311124,495181311137) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2934863/8388608:ℚ) (1892759031027,1892759031051) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (8599473/8388608:ℚ) (10401332167255,10401332167261) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (6502321/8388608:ℚ) (6678348510314,6678348510335) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw87,pw13,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_00111000 : Fin 3 → ℚ := ![(4835129/8388608:ℚ), (-436955/1048576:ℚ), (-2522235/1048576:ℚ)]

private def mixed_00111000 : ℚ := (-651681/131072:ℚ)

private def form_00111000 : CornerBilinear := cornerBilinearOf 0 shift_00111000 mixed_00111000

private theorem check_00111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111000) (cross:=mixed_00111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111000) (ps:=profiles) box_00111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt26 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw27,pw38,pw102] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00111001 : RayRectangle := box_0011100.half false true

private def box_001110010 : RayRectangle := box_00111001.half true false

private def pw156 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (389429/2097152:ℚ) (693542137482,693542137498) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (790219/2097152:ℚ) (2128934136826,2128934136851) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2093365/2097152:ℚ) (9971394147571,9971394147574) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1700149/2097152:ℚ) (7170375216013,7170375216032) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw87,pw156,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (1361327/8388608:ℚ) (560159387515,560159387529) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2308689/8388608:ℚ) (1293917933780,1293917933801) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (8177071/8388608:ℚ) (9603275482662,9603275482668) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (7652783/8388608:ℚ) (8645831161715,8645831161727) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw56,pw156,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw166 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw166.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001110010 : Fin 3 → ℚ := ![(6045585/4194304:ℚ), (141469/65536:ℚ), (139097/65536:ℚ)]

private def mixed_001110010 : ℚ := (267951/32768:ℚ)

private def form_001110010 : CornerBilinear := cornerBilinearOf 0 shift_001110010 mixed_001110010

private theorem check_001110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110010) (cross:=mixed_001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110010) (ps:=profiles) box_001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt32 pt27 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw120,pw17,pw146] (by decide +kernel) (gx:=gap8Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_001110011 : RayRectangle := box_00111001.half true true

private def pw167 := cornerPower qLo qHi (2064067/16777216:ℚ) (361152226830,361152226841) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4227389/16777216:ℚ) (1125034579778,1125034579797) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (16744131/16777216:ℚ) (9968762260272,9968762260275) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (14646979/16777216:ℚ) (8063653352943,8063653352958) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw56,pw13,![pw167,pw168,pw169,pw170]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw110.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001110011 : Fin 3 → ℚ := ![(7977723/8388608:ℚ), (469687/1048576:ℚ), (-258373/524288:ℚ)]

private def mixed_001110011 : ℚ := (-62037/65536:ℚ)

private def form_001110011 : CornerBilinear := cornerBilinearOf 0 shift_001110011 mixed_001110011

private theorem check_001110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110011) (cross:=mixed_001110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110011) (ps:=profiles) box_001110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw166,pw120,pw18,pw29] (by decide +kernel) (gx:=gap8Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111001 :=
  adaptiveCornerCheck_split box_00111001 true check_001110010 check_001110011

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_split box_0011100 false check_00111000 check_00111001

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw171 := cornerPower qLo qHi (42771/262144:ℚ) (564957210833,564957210847) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (104685/262144:ℚ) (2334242854038,2334242854064) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (288531/262144:ℚ) (11641735933209,11641735933224) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (173843/262144:ℚ) (5215189427039,5215189427065) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw19,pw48,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (2528683/33554432:ℚ) (166079540439,166079540447) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (7957077/33554432:ℚ) (1021890242827,1021890242846) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33985963/33554432:ℚ) (10204601469019,10204601469024) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (27694507/33554432:ℚ) (7377062529850,7377062529868) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw56,pw48,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw179.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_00111010 : Fin 3 → ℚ := ![(1798971/2097152:ℚ), (109953/524288:ℚ), (-459775/524288:ℚ)]

private def mixed_00111010 : ℚ := (-368675/262144:ℚ)

private def form_00111010 : CornerBilinear := cornerBilinearOf 0 shift_00111010 mixed_00111010

private theorem check_00111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111010) (cross:=mixed_00111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111010) (ps:=profiles) box_00111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt35 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw101,pw16,pw102] (by decide +kernel) (gx:=gap4Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw181 := cornerPower qLo qHi (1668655/33554432:ℚ) (85938206531,85938206537) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (6719953/33554432:ℚ) (781786369253,781786369270) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (35223087/33554432:ℚ) (10799585446111,10799585446120) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (26834479/33554432:ℚ) (7017278810155,7017278810175) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw56,pw66,![pw181,pw182,pw183,pw184]⟩

private def gap14Cap : ℚ := 4*(pw165.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw165 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111011 : Fin 3 → ℚ := ![(15518673/16777216:ℚ), (633553/2097152:ℚ), (207355/1048576:ℚ)]

private def mixed_00111011 : ℚ := (18807/262144:ℚ)

private def form_00111011 : CornerBilinear := cornerBilinearOf 0 shift_00111011 mixed_00111011

private theorem check_00111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111011) (cross:=mixed_00111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111011) (ps:=profiles) box_00111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt23 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw166,pw120,pw185,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def box_001111000 : RayRectangle := box_00111100.half true false

private def pw186 := cornerPower qLo qHi (903315/8388608:ℚ) (292410503499,292410503509) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1718125/8388608:ℚ) (810100912816,810100912832) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (7719059/8388608:ℚ) (8764807335452,8764807335463) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (8243347/8388608:ℚ) (9726934009135,9726934009140) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw13,pw156,![pw186,pw187,pw188,pw189]⟩

private def shift_001111000 : Fin 3 → ℚ := ![(3981833/4194304:ℚ), (24969/131072:ℚ), (21443/131072:ℚ)]

private def mixed_001111000 : ℚ := (175/512:ℚ)

private def form_001111000 : CornerBilinear := cornerBilinearOf 0 shift_001111000 mixed_001111000

private theorem check_001111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111000) (cross:=mixed_001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111000) (ps:=profiles) box_001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt33 pt29 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw137,pw17,pw18] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_001111001 : RayRectangle := box_00111100.half true true

private def pw190 := cornerPower qLo qHi (677315/8388608:ℚ) (185266006650,185266006658) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (1419837/8388608:ℚ) (598795382431,598795382445) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (8017347/8388608:ℚ) (9307667795909,9307667795917) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw190,pw191,pw192,pw192]⟩

private def shift_001111001 : Fin 3 → ℚ := ![(8542975/8388608:ℚ), (752313/1048576:ℚ), (278875/524288:ℚ)]

private def mixed_001111001 : ℚ := (206587/65536:ℚ)

private def form_001111001 : CornerBilinear := cornerBilinearOf 0 shift_001111001 mixed_001111001

private theorem check_001111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111001) (cross:=mixed_001111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111001) (ps:=profiles) box_001111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw166,pw155,pw17,pw17] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_split box_00111100 true check_001111000 check_001111001

private def box_00111101 : RayRectangle := box_0011110.half false true

private def box_001111010 : RayRectangle := box_00111101.half false false

private def pw193 := cornerPower qLo qHi (3614891/33554432:ℚ) (292619733539,292619733549) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (6870869/33554432:ℚ) (809796216517,809796216534) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (28780715/33554432:ℚ) (7840882101205,7840882101220) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (35072171/33554432:ℚ) (10726338580962,10726338580970) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw48,pw56,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (1831053/33554432:ℚ) (99566842717,99566842724) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (4460403/33554432:ℚ) (408297981184,408297981196) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (31191181/33554432:ℚ) (8906930101536,8906930101546) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (33288333/33554432:ℚ) (9874598502602,9874598502606) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw48,pw13,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_001111010 : Fin 3 → ℚ := ![(7994109/8388608:ℚ), (212363/1048576:ℚ), (88827/524288:ℚ)]

private def mixed_001111010 : ℚ := (20997/65536:ℚ)

private def form_001111010 : CornerBilinear := cornerBilinearOf 0 shift_001111010 mixed_001111010

private theorem check_001111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111010) (cross:=mixed_001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111010) (ps:=profiles) box_001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw64,pw146,pw52] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_001111011 : RayRectangle := box_00111101.half false true

private def pw202 := cornerPower qLo qHi (995449/33554432:ℚ) (37896914231,37896914235) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (3198855/33554432:ℚ) (241068834563,241068834572) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (30355577/33554432:ℚ) (8531709585098,8531709585111) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (34549881/33554432:ℚ) (10474269325766,10474269325772) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw66,pw13,![pw202,pw203,pw204,pw205]⟩

private def shift_001111011 : Fin 3 → ℚ := ![(8027957/8388608:ℚ), (280059/1048576:ℚ), (380401/2097152:ℚ)]

private def mixed_001111011 : ℚ := (67087/131072:ℚ)

private def form_001111011 : CornerBilinear := cornerBilinearOf 0 shift_001111011 mixed_001111011

private theorem check_001111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111011) (cross:=mixed_001111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111011) (ps:=profiles) box_001111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt30 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw180,pw29,pw38] (by decide +kernel) (gx:=gap14Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_split box_00111101 false check_001111010 check_001111011

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def box_0011111000 : RayRectangle := box_001111100.half false false

private def pw206 := cornerPower qLo qHi (1796691/16777216:ℚ) (289864930640,289864930650) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3446189/16777216:ℚ) (813817832267,813817832284) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (16476755/16777216:ℚ) (9717641617924,9717641617929) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (15428179/16777216:ℚ) (8755865474583,8755865474594) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw156,pw13,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (1014841/16777216:ℚ) (117221017925,117221017931) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (3179463/16777216:ℚ) (716270041941,716270041957) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16743481/16777216:ℚ) (9968148913558,9968148913561) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (14646329/16777216:ℚ) (8063086186534,8063086186548) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw156,pw48,![pw210,pw211,pw212,pw213]⟩

private def shift_0011111000 : Fin 3 → ℚ := ![(1981681/2097152:ℚ), (292663/524288:ℚ), (-407871/1048576:ℚ)]

private def mixed_0011111000 : ℚ := (35751/65536:ℚ)

private def form_0011111000 : CornerBilinear := cornerBilinearOf 0 shift_0011111000 mixed_0011111000

private theorem check_0011111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111000) (cross:=mixed_0011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111000) (ps:=profiles) box_0011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw155,pw18,pw29] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0011111001 : RayRectangle := box_001111100.half false true

private def pw214 := cornerPower qLo qHi (1815373/33554432:ℚ) (98218847150,98218847156) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (4476083/33554432:ℚ) (410575249852,410575249864) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (33272653/33554432:ℚ) (9867227397417,9867227397420) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (31175501/33554432:ℚ) (8899834366161,8899834366171) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw48,![pw214,pw215,pw216,pw217]⟩

private def shift_0011111001 : Fin 3 → ℚ := ![(9304855/8388608:ℚ), (94005/65536:ℚ), (1494315/1048576:ℚ)]

private def mixed_0011111001 : ℚ := (669813/65536:ℚ)

private def form_0011111001 : CornerBilinear := cornerBilinearOf 0 shift_0011111001 mixed_0011111001

private theorem check_0011111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111001) (cross:=mixed_0011111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111001) (ps:=profiles) box_0011111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt39 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw180,pw17,pw146] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_split box_001111100 false check_0011111000 check_0011111001

private def box_001111101 : RayRectangle := box_00111110.half true true

private def box_0011111010 : RayRectangle := box_001111101.half true false

private def pw218 := cornerPower qLo qHi (527395/8388608:ℚ) (124618390640,124618390646) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1831901/8388608:ℚ) (896759439187,896759439205) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (8653859/8388608:ℚ) (10505786181062,10505786181068) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (6818851/8388608:ℚ) (7200905893817,7200905893836) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw56,pw165,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (979351/33554432:ℚ) (36930168937,36930168941) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (4263529/33554432:ℚ) (380105572234,380105572245) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (33485207/33554432:ℚ) (9967320917588,9967320917591) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (30339479/33554432:ℚ) (8524539552771,8524539552783) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw165,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw227 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw227.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw228 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0011111010 : Fin 3 → ℚ := ![(15373397/16777216:ℚ), (137501/524288:ℚ), (-728653/524288:ℚ)]

private def mixed_0011111010 : ℚ := (-416919/65536:ℚ)

private def form_0011111010 : CornerBilinear := cornerBilinearOf 0 shift_0011111010 mixed_0011111010

private theorem check_0011111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111010) (cross:=mixed_0011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111010) (ps:=profiles) box_0011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw64,pw52,pw29] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0011111011 : RayRectangle := box_001111101.half true true

private def pw229 := cornerPower qLo qHi (178575/16777216:ℚ) (7464980736,7464980740) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1918577/16777216:ℚ) (321644674499,321644674509) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (16955791/16777216:ℚ) (10169226236818,10169226236822) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (14858639/16777216:ℚ) (8249121634970,8249121634984) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw66,![pw229,pw230,pw231,pw232]⟩

private def gap16Cap : ℚ := 4*(pw226.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw226 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111011 : Fin 3 → ℚ := ![(15822861/16777216:ℚ), (785647/2097152:ℚ), (-279189/524288:ℚ)]

private def mixed_0011111011 : ℚ := (-45319/16384:ℚ)

private def form_0011111011 : CornerBilinear := cornerBilinearOf 0 shift_0011111011 mixed_0011111011

private theorem check_0011111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111011) (cross:=mixed_0011111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111011) (ps:=profiles) box_0011111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt37 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw180,pw52,pw15] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_split box_001111101 true check_0011111010 check_0011111011

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def box_0011111100 : RayRectangle := box_001111110.half false false

private def pw233 := cornerPower qLo qHi (994935/33554432:ℚ) (37865904261,37865904265) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (3199369/33554432:ℚ) (241130231829,241130231838) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (32452215/33554432:ℚ) (9484386679621,9484386679628) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw48,pw48,![pw233,pw234,pw235,pw235]⟩

private def shift_0011111100 : Fin 3 → ℚ := ![(4043341/4194304:ℚ), (285907/1048576:ℚ), (270227/1048576:ℚ)]

private def mixed_0011111100 : ℚ := (57769/65536:ℚ)

private def form_0011111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111100 mixed_0011111100

private theorem check_0011111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111100) (cross:=mixed_0011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111100) (ps:=profiles) box_0011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt45 pt41 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw166,pw17,pw17] (by decide +kernel) (gx:=gap13Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0011111101 : RayRectangle := box_001111110.half false true

private def pw236 := cornerPower qLo qHi (63291/8388608:ℚ) (4326713087,4326713090) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (460997/8388608:ℚ) (100683949703,100683949709) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (7927611/8388608:ℚ) (9143090619096,9143090619105) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (8451899/8388608:ℚ) (10119847055965,10119847055969) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw66,pw48,![pw236,pw237,pw238,pw239]⟩

private def shift_0011111101 : Fin 3 → ℚ := ![(16288095/16777216:ℚ), (200319/524288:ℚ), (306291/1048576:ℚ)]

private def mixed_0011111101 : ℚ := (93833/65536:ℚ)

private def form_0011111101 : CornerBilinear := cornerBilinearOf 0 shift_0011111101 mixed_0011111101

private theorem check_0011111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111101) (cross:=mixed_0011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111101) (ps:=profiles) box_0011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt49 pt42 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw201,pw146,pw18] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_split box_001111110 false check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def box_00111111100 : RayRectangle := box_0011111110.half true false

private def pw240 := cornerPower qLo qHi (299943/16777216:ℚ) (16982080304,16982080307) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1272921/16777216:ℚ) (167869293019,167869293027) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (16552871/16777216:ℚ) (9788889206297,9788889206301) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (16028583/16777216:ℚ) (9302046155556,9302046155564) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw48,pw165,![pw240,pw241,pw242,pw243]⟩

private def shift_00111111100 : Fin 3 → ℚ := ![(17043561/16777216:ℚ), (277521/262144:ℚ), (142553/131072:ℚ)]

private def mixed_00111111100 : ℚ := (440973/32768:ℚ)

private def form_00111111100 : CornerBilinear := cornerBilinearOf 0 shift_00111111100 mixed_00111111100

private theorem check_00111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111100) (cross:=mixed_00111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111100) (ps:=profiles) box_00111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw201,pw17,pw146] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00111111101 : RayRectangle := box_0011111110.half true true

private def pw244 := cornerPower qLo qHi (2209/4194304:ℚ) (63643959,63643962) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (264353/4194304:ℚ) (125109732023,125109732030) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (4192095/4194304:ℚ) (9991653817170,9991653817173) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (3929951/4194304:ℚ) (9019629972910,9019629972919) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw48,pw66,![pw244,pw245,pw246,pw247]⟩

private def shift_00111111101 : Fin 3 → ℚ := ![(8192361/8388608:ℚ), (336877/524288:ℚ), (-88627/524288:ℚ)]

private def mixed_00111111101 : ℚ := (4643/32768:ℚ)

private def form_00111111101 : CornerBilinear := cornerBilinearOf 0 shift_00111111101 mixed_00111111101

private theorem check_00111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111101) (cross:=mixed_00111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111101) (ps:=profiles) box_00111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw201,pw18,pw146] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_split box_0011111110 true check_00111111100 check_00111111101

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def box_001111111100 : RayRectangle := box_00111111110.half false false

private def pw248 := cornerPower qLo qHi (37831/2097152:ℚ) (17225458144,17225458148) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (158777/2097152:ℚ) (167304244190,167304244198) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2003911/2097152:ℚ) (9304534388616,9304534388624) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (2069447/2097152:ℚ) (9791424726644,9791424726648) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw165,pw48,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (126541/16777216:ℚ) (4324492091,4324492094) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (922035/16777216:ℚ) (100691046145,100691046151) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (16379469/16777216:ℚ) (9626858045137,9626858045143) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw165,pw165,![pw252,pw253,pw254,pw254]⟩

private def shift_001111111100 : Fin 3 → ℚ := ![(16374115/16777216:ℚ), (220319/524288:ℚ), (214909/524288:ℚ)]

private def mixed_001111111100 : ℚ := (42835/16384:ℚ)

private def form_001111111100 : CornerBilinear := cornerBilinearOf 0 shift_001111111100 mixed_001111111100

private theorem check_001111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111100) (cross:=mixed_001111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111100) (ps:=profiles) box_001111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw110,pw17,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_001111111101 : RayRectangle := box_00111111110.half false true

private def pw255 := cornerPower qLo qHi (949/8388608:ℚ) (5559892,5559895) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (261195/8388608:ℚ) (40916390122,40916390127) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (8127413/8388608:ℚ) (9511006207656,9511006207662) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (8389557/8388608:ℚ) (10001793121314,10001793121317) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw66,pw165,![pw255,pw256,pw257,pw258]⟩

private def shift_001111111101 : Fin 3 → ℚ := ![(4132911/4194304:ℚ), (47231/65536:ℚ), (34365/65536:ℚ)]

private def mixed_001111111101 : ℚ := (51423/8192:ℚ)

private def form_001111111101 : CornerBilinear := cornerBilinearOf 0 shift_001111111101 mixed_001111111101

private theorem check_001111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111101) (cross:=mixed_001111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111101) (ps:=profiles) box_001111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt50 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw228,pw17,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_split box_00111111110 false check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def box_0011111111100 : RayRectangle := box_001111111110.half true false

private def pw259 := cornerPower qLo qHi (415557/33554432:ℚ) (9490463911,9490463915) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2205883/33554432:ℚ) (133754675824,133754675831) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (33445701/33554432:ℚ) (9948688998407,9948688998410) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (31872837/33554432:ℚ) (9217414187322,9217414187330) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw48,pw226,![pw259,pw260,pw261,pw262]⟩

private def pw263 := cornerPower qLo qHi (51579/16777216:ℚ) (1042756118,1042756121) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (734853/16777216:ℚ) (70274482436,70274482441) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (16566651/16777216:ℚ) (9801808358393,9801808358397) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (16304507/16777216:ℚ) (9557121116499,9557121116505) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw165,pw226,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw268 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw268.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111100 : Fin 3 → ℚ := ![(2056557/2097152:ℚ), (123147/262144:ℚ), (146625/262144:ℚ)]

private def mixed_0011111111100 : ℚ := (34405/8192:ℚ)

private def form_0011111111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111111100 mixed_0011111111100

private theorem check_0011111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111100) (cross:=mixed_0011111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111100) (ps:=profiles) box_0011111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw228,pw17,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0011111111101 : RayRectangle := box_001111111110.half true true

private def pw269 := cornerPower qLo qHi (77809/33554432:ℚ) (666910427,666910430) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1126385/33554432:ℚ) (46096225831,46096225836) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (33476623/33554432:ℚ) (9963271415857,9963271415860) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (32428047/33554432:ℚ) (9473194105122,9473194105129) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw165,pw66,![pw269,pw270,pw271,pw272]⟩

private def gap18Cap : ℚ := 4*(pw267.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw267 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111101 : Fin 3 → ℚ := ![(8319635/8388608:ℚ), (464151/524288:ℚ), (333439/262144:ℚ)]

private def mixed_0011111111101 : ℚ := (126131/4096:ℚ)

private def form_0011111111101 : CornerBilinear := cornerBilinearOf 0 shift_0011111111101 mixed_0011111111101

private theorem check_0011111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111101) (cross:=mixed_0011111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111101) (ps:=profiles) box_0011111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt52 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw228,pw17,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_split box_001111111110 true check_0011111111100 check_0011111111101

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw273 := cornerPower qLo qHi (21865/8388608:ℚ) (802696430,802696433) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (152937/8388608:ℚ) (17517379729,17517379732) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (8235671/8388608:ℚ) (9712582154286,9712582154290) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (8366743/8388608:ℚ) (9958719282206,9958719282209) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw66,pw226,![pw273,pw274,pw275,pw276]⟩

private def shift_0011111111110 : Fin 3 → ℚ := ![(4149625/4194304:ℚ), (196169/262144:ℚ), (21361/32768:ℚ)]

private def mixed_0011111111110 : ℚ := (14667/2048:ℚ)

private def form_0011111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111110 mixed_0011111111110

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111110) (cross:=mixed_0011111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111110) (ps:=profiles) box_0011111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt55 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw179,pw17,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def box_00111111111110 : RayRectangle := box_0011111111111.half false false

private def pw277 := cornerPower qLo qHi (3791/33554432:ℚ) (5548289,5548292) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1044785/33554432:ℚ) (40916700480,40916700484) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33033935/33554432:ℚ) (9755258175734,9755258175739) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw226,pw226,![pw277,pw278,pw279,pw279]⟩

private def pw280 := cornerPower qLo qHi (88765/33554432:ℚ) (821762391,821762394) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (613053/33554432:ℚ) (17576644538,17576644542) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (33465667/33554432:ℚ) (9958103805501,9958103805504) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (32941379/33554432:ℚ) (9711972336346,9711972336351) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw226,pw66,![pw280,pw281,pw282,pw283]⟩

private def shift_00111111111110 : Fin 3 → ℚ := ![(16677495/16777216:ℚ), (62797/65536:ℚ), (257999/262144:ℚ)]

private def mixed_00111111111110 : ℚ := (88411/4096:ℚ)

private def form_00111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111110 mixed_00111111111110

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111110) (cross:=mixed_00111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111110) (ps:=profiles) box_00111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw179,pw17,pw17] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_00111111111111 : RayRectangle := box_0011111111111.half false true

private def box_001111111111110 : RayRectangle := box_00111111111111.half true false

private def pw284 := cornerPower qLo qHi (11101/16777216:ℚ) (91377046,91377049) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (404317/16777216:ℚ) (27260512233,27260512237) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (16635043/16777216:ℚ) (9866020854522,9866020854526) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (16503971/16777216:ℚ) (9743094806664,9743094806668) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw226,pw267,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (22755/4194304:ℚ) (2565286052,2565286055) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (55523/4194304:ℚ) (10547367199,10547367202) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (4138781/4194304:ℚ) (9791001029484,9791001029489) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (4171549/4194304:ℚ) (9914148925840,9914148925844) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw66,pw267,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw293 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw293.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw293 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111111110 : Fin 3 → ℚ := ![(4125149/4194304:ℚ), (33719/262144:ℚ), (9123/32768:ℚ)]

private def mixed_001111111111110 : ℚ := (-68587/2048:ℚ)

private def form_001111111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111111110 mixed_001111111111110

private theorem check_001111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111110) (cross:=mixed_001111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111110) (ps:=profiles) box_001111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001111111111111 : RayRectangle := box_00111111111111.half true true

private def box_0011111111111110 : RayRectangle := box_001111111111111.half false false

private def pw294 := cornerPower qLo qHi (87463/33554432:ℚ) (802740070,802740074) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (611751/33554432:ℚ) (17517515885,17517515889) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (33204825/33554432:ℚ) (9835365134571,9835365134575) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw267,pw267,![pw294,pw295,pw296,pw296]⟩

private def pw297 := cornerPower qLo qHi (91397/16777216:ℚ) (2582147110,2582147113) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (222469/16777216:ℚ) (10575758612,10575758615) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (16685819/16777216:ℚ) (9913793903592,9913793903596) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (16554747/16777216:ℚ) (9790647641233,9790647641237) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw267,pw66,![pw297,pw298,pw299,pw300]⟩

private def gap20Cap : ℚ := 4*(pw292.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw292 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111111110 : Fin 3 → ℚ := ![(16500393/16777216:ℚ), (37043/131072:ℚ), (6973/131072:ℚ)]

private def mixed_0011111111111110 : ℚ := (-899/32:ℚ)

private def form_0011111111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111110 mixed_0011111111111110

private theorem check_0011111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111110) (cross:=mixed_0011111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111110) (ps:=profiles) box_0011111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt61 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_0011111111111111 : RayRectangle := box_001111111111111.half false true

private def pw301 := cornerPower qLo qHi (301305/33554432:ℚ) (5701488069,5701488072) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (33253127/33554432:ℚ) (9858051143404,9858051143408) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw301,pw301,pw302,pw302]⟩

private def shift_0011111111111111 : Fin 3 → ℚ := ![(16475911/16777216:ℚ), (12561/131072:ℚ), (11807/131072:ℚ)]

private def mixed_0011111111111111 : ℚ := (-11967/512:ℚ)

private def form_0011111111111111 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111111 mixed_0011111111111111

private theorem check_0011111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111111) (cross:=mixed_0011111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111111) (ps:=profiles) box_0011111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt63 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_001111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111 :=
  adaptiveCornerCheck_split box_001111111111111 false check_0011111111111110 check_0011111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_split box_00111111111111 true check_001111111111110 check_001111111111111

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

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw303 := cornerPower qLo qHi (3298111/16777216:ℚ) (759094607505,759094607521) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (5090497/16777216:ℚ) (1510265433856,1510265433879) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (28463935/16777216:ℚ) (23113612834780,23113612834913) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw303,pw304,pw303,pw305]⟩

private def pw306 := cornerPower qLo qHi (71107/8388608:ℚ) (5203676415,5203676419) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (4123197/8388608:ℚ) (3244211056073,3244211056101) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (12511805/8388608:ℚ) (18845043532828,18845043532911) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw306,pw306,pw307,pw308]⟩

private def gap21Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw309 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(15372723/16777216:ℚ), (2628023/8388608:ℚ), (277845/4194304:ℚ)]

private def mixed_0100 : ℚ := (238067/1048576:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 0 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw85,pw75,pw309] (by decide +kernel) (gx:=gap21Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw310 := cornerPower qLo qHi (1368413/16777216:ℚ) (188262590934,188262590942) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (2825891/16777216:ℚ) (594195409065,594195409079) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (9757021/16777216:ℚ) (4235411557068,4235411557095) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (22339933/16777216:ℚ) (15743781708086,15743781708138) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw56,pw19,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (74325/8388608:ℚ) (5581839210,5581839214) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (6217131/8388608:ℚ) (6220088528232,6220088528255) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (10411435/8388608:ℚ) (14083230205437,14083230205472) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw56,pw56,![pw314,pw314,pw315,pw316]⟩

private def gap22Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010100 : Fin 3 → ℚ := ![(15773191/16777216:ℚ), (1866903/4194304:ℚ), (478079/4194304:ℚ)]

private def mixed_010100 : ℚ := (682099/1048576:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 0 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt30 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw137,pw51,pw121] (by decide +kernel) (gx:=gap22Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw317 := cornerPower qLo qHi (124951/4194304:ℚ) (38148173921,38148173925) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (399337/4194304:ℚ) (240572254573,240572254582) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (3270679/4194304:ℚ) (6742007155094,6742007155115) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (4843543/4194304:ℚ) (12562188777343,12562188777365) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw13,pw56,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (300315/33554432:ℚ) (5671824847,5671824850) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (29059813/33554432:ℚ) (7961737892746,7961737892761) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (37448421/33554432:ℚ) (11900816201596,11900816201613) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw321,pw321,pw322,pw323]⟩

private def gap23Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010100 : Fin 3 → ℚ := ![(8027957/8388608:ℚ), (152277/262144:ℚ), (380401/2097152:ℚ)]

private def mixed_01010100 : ℚ := (104207/65536:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 0 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt42 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw166,pw15,pw185] (by decide +kernel) (gx:=gap23Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw324 := cornerPower qLo qHi (253815/33554432:ℚ) (4344360560,4344360563) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (1843337/33554432:ℚ) (100627617429,100627617435) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (29613943/33554432:ℚ) (8203704160082,8203704160096) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (35905399/33554432:ℚ) (11133033967625,11133033967637) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw48,pw13,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (150529/16777216:ℚ) (5694081899,5694081902) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (15578111/16777216:ℚ) (8891112821433,8891112821443) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (17675263/16777216:ℚ) (10861580939316,10861580939325) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw48,pw48,![pw328,pw328,pw329,pw330]⟩

private def gap24Cap : ℚ := 4*(pw165.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw165 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010100 : Fin 3 → ℚ := ![(16288095/16777216:ℚ), (340883/524288:ℚ), (306291/1048576:ℚ)]

private def mixed_0101010100 : ℚ := (46853/16384:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 0 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt50 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw110,pw146,pw38] (by decide +kernel) (gx:=gap24Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw331 := cornerPower qLo qHi (3833/33554432:ℚ) (5646030,5646033) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (1044743/33554432:ℚ) (40914093505,40914093509) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (31461113/33554432:ℚ) (9029410379399,9029410379408) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (34606841/33554432:ℚ) (10501651975356,10501651975363) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw165,pw48,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (301243/33554432:ℚ) (5699628696,5699628699) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (32204613/33554432:ℚ) (9369949595425,9369949595432) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (34301765/33554432:ℚ) (10355299487113,10355299487118) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw165,pw165,![pw335,pw335,pw336,pw337]⟩

private def gap25Cap : ℚ := 4*(pw226.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw226 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010100 : Fin 3 → ℚ := ![(4132911/4194304:ℚ), (163541/524288:ℚ), (34365/65536:ℚ)]

private def mixed_010101010100 : ℚ := (-13927/4096:ℚ)

private def form_010101010100 : CornerBilinear := cornerBilinearOf 0 shift_010101010100 mixed_010101010100

private theorem check_010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010100) (cross:=mixed_010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010100) (ps:=profiles) box_010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt55 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw179,pw17,pw52] (by decide +kernel) (gx:=gap25Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def box_01010101010100 : RayRectangle := box_0101010101010.half true false

private def pw338 := cornerPower qLo qHi (87435/33554432:ℚ) (802332796,802332799) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (611723/33554432:ℚ) (17516245109,17516245113) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (32418421/33554432:ℚ) (9468737514088,9468737514095) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (33991285/33554432:ℚ) (10207134323389,10207134323393) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw226,pw165,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (150645/16777216:ℚ) (5701038200,5701038203) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (16364427/16777216:ℚ) (9612849512576,9612849512582) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (16888715/16777216:ℚ) (10105538921669,10105538921672) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw226,pw226,![pw342,pw342,pw343,pw344]⟩

private def gap26Cap : ℚ := 4*(pw267.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw267 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101010100 : Fin 3 → ℚ := ![(4149625/4194304:ℚ), (-74285/262144:ℚ), (21361/32768:ℚ)]

private def mixed_01010101010100 : ℚ := (-122599/4096:ℚ)

private def form_01010101010100 : CornerBilinear := cornerBilinearOf 0 shift_01010101010100 mixed_01010101010100

private theorem check_01010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010100) (cross:=mixed_01010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010100) (ps:=profiles) box_01010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt59 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw18] (by decide +kernel) (gx:=gap26Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01010101010101 : RayRectangle := box_0101010101010.half true true

private def pt79 : CornerPoint qLo qHi := ⟨pw226,pw66,![pw274,pw273,pw275,pw276]⟩

private def shift_01010101010101 : Fin 3 → ℚ := ![(16475911/16777216:ℚ), (-48299/262144:ℚ), (48299/262144:ℚ)]

private def mixed_01010101010101 : ℚ := (-96613/4096:ℚ)

private def form_01010101010101 : CornerBilinear := cornerBilinearOf 0 shift_01010101010101 mixed_01010101010101

private theorem check_01010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010101) (cross:=mixed_01010101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010101) (ps:=profiles) box_01010101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt66 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw18] (by decide +kernel) (gx:=gap26Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101010 :=
  adaptiveCornerCheck_split box_0101010101010 true check_01010101010100 check_01010101010101

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def pt80 : CornerPoint qLo qHi := ⟨pw165,pw66,![pw256,pw255,pw257,pw258]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw268.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101011 : Fin 3 → ℚ := ![(4149625/4194304:ℚ), (-21361/32768:ℚ), (219199/524288:ℚ)]

private def mixed_0101010101011 : ℚ := (-27403/1024:ℚ)

private def form_0101010101011 : CornerBilinear := cornerBilinearOf 0 shift_0101010101011 mixed_0101010101011

private theorem check_0101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101011) (cross:=mixed_0101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101011) (ps:=profiles) box_0101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw18] (by decide +kernel) (gx:=gap27Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101 :=
  adaptiveCornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def pt81 : CornerPoint qLo qHi := ⟨pw48,pw66,![pw237,pw236,pw238,pw239]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw227.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101011 : Fin 3 → ℚ := ![(4132911/4194304:ℚ), (-34365/65536:ℚ), (61785/131072:ℚ)]

private def mixed_01010101011 : ℚ := (-494317/32768:ℚ)

private def form_01010101011 : CornerBilinear := cornerBilinearOf 0 shift_01010101011 mixed_01010101011

private theorem check_01010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011) (cross:=mixed_01010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011) (ps:=profiles) box_01010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt80 pt74 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw227,pw17,pw52] (by decide +kernel) (gx:=gap28Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def pt82 : CornerPoint qLo qHi := ⟨pw13,pw66,![pw203,pw202,pw204,pw205]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw179.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101011 : Fin 3 → ℚ := ![(16288095/16777216:ℚ), (-306291/1048576:ℚ), (400043/1048576:ℚ)]

private def mixed_010101011 : ℚ := (-800737/131072:ℚ)

private def form_010101011 : CornerBilinear := cornerBilinearOf 0 shift_010101011 mixed_010101011

private theorem check_010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011) (cross:=mixed_010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011) (ps:=profiles) box_010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt81 pt72 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw179,pw146,pw16] (by decide +kernel) (gx:=gap29Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def pt83 : CornerPoint qLo qHi := ⟨pw56,pw66,![pw148,pw147,pw149,pw150]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw110.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw345 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0101011 : Fin 3 → ℚ := ![(8027957/8388608:ℚ), (-380401/2097152:ℚ), (588243/2097152:ℚ)]

private def mixed_0101011 : ℚ := (-1180645/524288:ℚ)

private def form_0101011 : CornerBilinear := cornerBilinearOf 0 shift_0101011 mixed_0101011

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011) (cross:=mixed_0101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011) (ps:=profiles) box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt82 pt70 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw166,pw110,pw15,pw345] (by decide +kernel) (gx:=gap30Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def pt84 : CornerPoint qLo qHi := ⟨pw19,pw66,![pw71,pw70,pw72,pw73]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw64.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw346 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_01011 : Fin 3 → ℚ := ![(15773191/16777216:ℚ), (-478079/4194304:ℚ), (1626503/8388608:ℚ)]

private def mixed_01011 : ℚ := (-1651129/2097152:ℚ)

private def form_01011 : CornerBilinear := cornerBilinearOf 0 shift_01011 mixed_01011

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011) (cross:=mixed_01011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011) (ps:=profiles) box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt83 pt68 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw180,pw51,pw346] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def pw347 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw347,pw347,pw347,pw348]⟩

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw68,pw67,pw67,pw69]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := 4*(pw19.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw19 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw349 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(15372723/16777216:ℚ), (-277845/4194304:ℚ), (2004537/16777216:ℚ)]

private def mixed_011 : ℚ := (-1086167/4194304:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 0 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw101,pw75,pw349] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw350 := cornerPower qLo qHi (4054839/33554432:ℚ) (351041949266,351041949277) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (12722377/33554432:ℚ) (2150022026538,2150022026563) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (54386487/33554432:ℚ) (21499670454472,21499670454585) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw350,pw351,pw352,pw350]⟩

private def pw353 := cornerPower qLo qHi (484745/16777216:ℚ) (36342544010,36342544015) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (24681079/16777216:ℚ) (18437831583281,18437831583360) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (7903863/16777216:ℚ) (3033239325326,3033239325353) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw353,pw353,pw354,pw355]⟩

private def pw356 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw357 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def pw358 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(14819169/16777216:ℚ), (458677/2097152:ℚ), (1088209/2097152:ℚ)]

private def mixed_1000 : ℚ := (1529571/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt87 pt23 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw356,pw50,pw357,pw358] (by decide +kernel) (gx:=gap5Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw359 := cornerPower qLo qHi (1359259/33554432:ℚ) (62090141837,62090141843) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (7029349/33554432:ℚ) (839599789147,839599789164) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (43302299/33554432:ℚ) (14981390736269,14981390736313) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (18136475/33554432:ℚ) (3771401407459,3771401407487) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw19,pw56,![pw359,pw360,pw361,pw362]⟩

private def pw363 := cornerPower qLo qHi (420653/16777216:ℚ) (29026757095,29026757100) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (20550867/16777216:ℚ) (13792768481650,13792768481683) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (12162259/16777216:ℚ) (6005812732484,6005812732508) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw56,pw56,![pw363,pw363,pw364,pw365]⟩

private def shift_100100 : Fin 3 → ℚ := ![(15518673/16777216:ℚ), (633553/2097152:ℚ), (75343/131072:ℚ)]

private def mixed_100100 : ℚ := (726633/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt89 pt37 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw96,pw65,pw76] (by decide +kernel) (gx:=gap4Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw366 := cornerPower qLo qHi (121925/16777216:ℚ) (4077145339,4077145342) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1975227/16777216:ℚ) (336826902883,336826902894) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (18996293/16777216:ℚ) (12176068544661,12176068544680) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (12704837/16777216:ℚ) (6435977432489,6435977432511) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw56,pw13,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (96779/4194304:ℚ) (25445355597,25445355601) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (4621813/4194304:ℚ) (11662994656631,11662994656646) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (3573237/4194304:ℚ) (7756926020554,7756926020570) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw370,pw370,pw371,pw372]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(15822861/16777216:ℚ), (785647/2097152:ℚ), (1259193/2097152:ℚ)]

private def mixed_10010100 : ℚ := (293423/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt91 pt48 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw180,pw185,pw15] (by decide +kernel) (gx:=gap9Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw373 := cornerPower qLo qHi (43713/33554432:ℚ) (267400633,267400636) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (2140865/33554432:ℚ) (127560217674,127560217681) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (35607871/33554432:ℚ) (10987170829778,10987170829788) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (29316415/33554432:ℚ) (8073453258297,8073453258311) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw13,pw48,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (740023/33554432:ℚ) (23686571842,23686571846) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (34911561/33554432:ℚ) (10648589014731,10648589014738) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (30717257/33554432:ℚ) (8693387016697,8693387016708) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw48,pw48,![pw377,pw377,pw378,pw379]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(8192361/8388608:ℚ), (336877/524288:ℚ), (4737/1048576:ℚ)]

private def mixed_1001010100 : ℚ := (-20093/4096:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt93 pt52 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw110,pw52,pw29] (by decide +kernel) (gx:=gap13Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def box_1001010101000 : RayRectangle := box_100101010100.half true false

private def pw380 := cornerPower qLo qHi (33755/8388608:ℚ) (1597560227,1597560230) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (426971/8388608:ℚ) (89162335476,89162335482) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (8485925/8388608:ℚ) (10184495835271,10184495835275) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (7830565/8388608:ℚ) (8966329425910,8966329425920) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw48,pw226,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (240665/16777216:ℚ) (11979193771,11979193774) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (502809/16777216:ℚ) (38512340342,38512340347) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (16798695/16777216:ℚ) (10020299050093,10020299050096) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (16012263/16777216:ℚ) (9287039181363,9287039181370) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw165,pw226,![pw384,pw385,pw386,pw387]⟩

private def shift_1001010101000 : Fin 3 → ℚ := ![(8319635/8388608:ℚ), (464151/524288:ℚ), (-213775/131072:ℚ)]

private def mixed_1001010101000 : ℚ := (-286173/8192:ℚ)

private def form_1001010101000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101000 mixed_1001010101000

private theorem check_1001010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101000) (cross:=mixed_1001010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101000) (ps:=profiles) box_1001010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt95 pt58 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw228,pw18,pw146] (by decide +kernel) (gx:=gap15Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1001010101001 : RayRectangle := box_100101010100.half true true

private def pw388 := cornerPower qLo qHi (36901/4194304:ℚ) (5519714057,5519714061) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (167973/4194304:ℚ) (60973486272,60973486277) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (4288475/4194304:ℚ) (10358187271802,10358187271807) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (3895259/4194304:ℚ) (8893758944496,8893758944506) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw48,pw165,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (361377/16777216:ℚ) (22816491981,22816491984) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (16940127/16777216:ℚ) (10154340369488,10154340369492) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (15891551/16777216:ℚ) (9176317072691,9176317072699) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw165,pw165,![pw392,pw392,pw393,pw394]⟩

private def shift_1001010101001 : Fin 3 → ℚ := ![(4068059/4194304:ℚ), (129607/262144:ℚ), (-15129/65536:ℚ)]

private def mixed_1001010101001 : ℚ := (-20309/2048:ℚ)

private def form_1001010101001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101001 mixed_1001010101001

private theorem check_1001010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101001) (cross:=mixed_1001010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101001) (ps:=profiles) box_1001010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt97 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw179,pw18,pw146] (by decide +kernel) (gx:=gap15Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_split box_100101010100 true check_1001010101000 check_1001010101001

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def box_10010101010100 : RayRectangle := box_1001010101010.half true false

private def box_100101010101000 : RayRectangle := box_10010101010100.half true false

private def pw395 := cornerPower qLo qHi (340217/33554432:ℚ) (6911852665,6911852668) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (1126649/33554432:ℚ) (46113350856,46113350860) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (33476359/33554432:ℚ) (9963146883492,9963146883495) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (32165639/33554432:ℚ) (9351983265680,9351983265687) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw165,pw267,![pw395,pw396,pw397,pw398]⟩

private def pw399 := cornerPower qLo qHi (174379/16777216:ℚ) (7188886289,7188886292) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (305451/16777216:ℚ) (17478999266,17478999270) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (16733909/16777216:ℚ) (9959118288398,9959118288402) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (16340693/16777216:ℚ) (9590761483401,9590761483407) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw226,pw267,![pw399,pw400,pw401,pw402]⟩

private def gap35Cap : ℚ := 4*(pw292.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw292 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101000 : Fin 3 → ℚ := ![(16677495/16777216:ℚ), (62797/65536:ℚ), (-63253/65536:ℚ)]

private def mixed_100101010101000 : ℚ := (2415/2048:ℚ)

private def form_100101010101000 : CornerBilinear := cornerBilinearOf 0 shift_100101010101000 mixed_100101010101000

private theorem check_100101010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101000) (cross:=mixed_100101010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101000) (ps:=profiles) box_100101010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt99 pt61 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw179,pw17,pw17] (by decide +kernel) (gx:=gap17Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_100101010101001 : RayRectangle := box_10010101010100.half true true

private def pw403 := cornerPower qLo qHi (609975/33554432:ℚ) (17436979763,17436979767) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (33468745/33554432:ℚ) (9959555504086,9959555504089) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (32420169/33554432:ℚ) (9469546735729,9469546735735) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw226,pw226,![pw403,pw403,pw404,pw405]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw293.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw293 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101001 : Fin 3 → ℚ := ![(8400619/8388608:ℚ), (373707/262144:ℚ), (-250249/131072:ℚ)]

private def mixed_100101010101001 : ℚ := (-15013/256:ℚ)

private def form_100101010101001 : CornerBilinear := cornerBilinearOf 0 shift_100101010101001 mixed_100101010101001

private theorem check_100101010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101001) (cross:=mixed_100101010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101001) (ps:=profiles) box_100101010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt96 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw179,pw18,pw17] (by decide +kernel) (gx:=gap17Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_10010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_split box_10010101010100 true check_100101010101000 check_100101010101001

private def box_10010101010101 : RayRectangle := box_1001010101010.half true true

private def pw406 := cornerPower qLo qHi (497281/16777216:ℚ) (37843406783,37843406788) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (235137/16777216:ℚ) (11546017413,11546017416) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (16804223/16777216:ℚ) (10025525826953,10025525826957) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (16017791/16777216:ℚ) (9292121424493,9292121424501) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw226,pw165,![pw406,pw407,pw408,pw409]⟩

private def shift_10010101010101 : Fin 3 → ℚ := ![(8283173/8388608:ℚ), (138331/131072:ℚ), (-132803/131072:ℚ)]

private def mixed_10010101010101 : ℚ := (-143163/4096:ℚ)

private def form_10010101010101 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101 mixed_10010101010101

private theorem check_10010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101) (cross:=mixed_10010101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101) (ps:=profiles) box_10010101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw18,pw146] (by decide +kernel) (gx:=gap17Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 true check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def box_10010101010110 : RayRectangle := box_1001010101011.half true false

private def box_100101010101100 : RayRectangle := box_10010101010110.half false false

private def box_1001010101011000 : RayRectangle := box_100101010101100.half true false

private def pw410 := cornerPower qLo qHi (176707/16777216:ℚ) (7341593230,7341593233) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (16731581/16777216:ℚ) (9956922412544,9956922412547) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (16469437/16777216:ℚ) (9710801805877,9710801805881) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw267,pw267,![pw410,pw410,pw411,pw412]⟩

private def shift_1001010101011000 : Fin 3 → ℚ := ![(16500393/16777216:ℚ), (37043/131072:ℚ), (49825/131072:ℚ)]

private def mixed_1001010101011000 : ℚ := (89373/1024:ℚ)

private def form_1001010101011000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011000 mixed_1001010101011000

private theorem check_1001010101011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011000) (cross:=mixed_1001010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011000) (ps:=profiles) box_1001010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt100 pt65 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap19Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1001010101011001 : RayRectangle := box_100101010101100.half true true

private def pw413 := cornerPower qLo qHi (619509/33554432:ℚ) (17870920059,17870920062) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (357365/33554432:ℚ) (7472104540,7472104543) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (33459211/33554432:ℚ) (9955059170952,9955059170955) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (32672779/33554432:ℚ) (9586758443094,9586758443099) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw267,pw226,![pw413,pw414,pw415,pw416]⟩

private def shift_1001010101011001 : Fin 3 → ℚ := ![(16690119/16777216:ℚ), (65647/65536:ℚ), (-139901/131072:ℚ)]

private def mixed_1001010101011001 : ℚ := (-2439/512:ℚ)

private def form_1001010101011001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011001 mixed_1001010101011001

private theorem check_1001010101011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011001) (cross:=mixed_1001010101011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011001) (ps:=profiles) box_1001010101011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt101 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap19Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_100101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101100 :=
  adaptiveCornerCheck_split box_100101010101100 true check_1001010101011000 check_1001010101011001

private def box_100101010101101 : RayRectangle := box_10010101010110.half false true

private def box_1001010101011010 : RayRectangle := box_100101010101101.half true false

private def box_10010101010110100 : RayRectangle := box_1001010101011010.half true false

private def pw417 := cornerPower qLo qHi (119935/16777216:ℚ) (3972178385,3972178388) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (185471/16777216:ℚ) (7927017402,7927017405) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (16722817/16777216:ℚ) (9948657410628,9948657410631) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (16526209/16777216:ℚ) (9763910663079,9763910663084) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw267,pw292,![pw417,pw418,pw419,pw420]⟩

private def pw421 := cornerPower qLo qHi (185083/16777216:ℚ) (7900749908,7900749912) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (119547/16777216:ℚ) (3951830362,3951830365) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (16657669/16777216:ℚ) (9887298206502,9887298206506) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (16592133/16777216:ℚ) (9825715039124,9825715039128) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw66,pw292,![pw421,pw422,pw423,pw424]⟩

private def pw425 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap37Cap : ℚ := 4*(pw425.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw425 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010110100 : Fin 3 → ℚ := ![(16475911/16777216:ℚ), (12561/131072:ℚ), (-3325/65536:ℚ)]

private def mixed_10010101010110100 : ℚ := (-11785/512:ℚ)

private def form_10010101010110100 : CornerBilinear := cornerBilinearOf 0 shift_10010101010110100 mixed_10010101010110100

private theorem check_10010101010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110100) (cross:=mixed_10010101010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110100) (ps:=profiles) box_10010101010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt105 pt66 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_10010101010110101 : RayRectangle := box_1001010101011010.half true true

private def pt107 : CornerPoint qLo qHi := ⟨pw66,pw267,![pw298,pw297,pw299,pw300]⟩

private def pw426 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw426.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010110101 : Fin 3 → ℚ := ![(8240911/8388608:ℚ), (-9499/32768:ℚ), (-2309/16384:ℚ)]

private def mixed_10010101010110101 : ℚ := (9693/128:ℚ)

private def form_10010101010110101 : CornerBilinear := cornerBilinearOf 0 shift_10010101010110101 mixed_10010101010110101

private theorem check_10010101010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110101) (cross:=mixed_10010101010110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110101) (ps:=profiles) box_10010101010110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt103 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1001010101011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011010 :=
  adaptiveCornerCheck_split box_1001010101011010 true check_10010101010110100 check_10010101010110101

private def box_1001010101011011 : RayRectangle := box_100101010101101.half true true

private def pw427 := cornerPower qLo qHi (312833/16777216:ℚ) (18153243085,18153243089) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (50689/16777216:ℚ) (1014382404,1014382407) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (16726527/16777216:ℚ) (9952155864229,9952155864232) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (16464383/16777216:ℚ) (9706079092562,9706079092567) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw66,pw226,![pw427,pw428,pw429,pw430]⟩

private def shift_1001010101011011 : Fin 3 → ℚ := ![(8256503/8388608:ℚ), (-45819/131072:ℚ), (-6207/16384:ℚ)]

private def mixed_1001010101011011 : ℚ := (85367/1024:ℚ)

private def form_1001010101011011 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011011 mixed_1001010101011011

private theorem check_1001010101011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011011) (cross:=mixed_1001010101011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011011) (ps:=profiles) box_1001010101011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt104 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_100101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101101 :=
  adaptiveCornerCheck_split box_100101010101101 true check_1001010101011010 check_1001010101011011

private theorem check_10010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_split box_10010101010110 false check_100101010101100 check_100101010101101

private def box_10010101010111 : RayRectangle := box_1001010101011.half true true

private def box_100101010101110 : RayRectangle := box_10010101010111.half false false

private def pw431 := cornerPower qLo qHi (1112127/33554432:ℚ) (45174838137,45174838142) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (325695/33554432:ℚ) (6450115409,6450115413) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (33490881/33554432:ℚ) (9969997960293,9969997960296) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (32180161/33554432:ℚ) (9358676165152,9358676165159) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw267,pw165,![pw431,pw432,pw433,pw434]⟩

private def shift_100101010101110 : Fin 3 → ℚ := ![(8374411/8388608:ℚ), (229569/131072:ℚ), (-338505/262144:ℚ)]

private def mixed_100101010101110 : ℚ := (-108031/2048:ℚ)

private def form_100101010101110 : CornerBilinear := cornerBilinearOf 0 shift_100101010101110 mixed_100101010101110

private theorem check_100101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110) (cross:=mixed_100101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110) (ps:=profiles) box_100101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt102 pt104 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw227,pw18,pw17] (by decide +kernel) (gx:=gap19Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100101010101111 : RayRectangle := box_10010101010111.half false true

private def pw435 := cornerPower qLo qHi (581107/16777216:ℚ) (48441731796,48441731801) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (56819/16777216:ℚ) (1215581075,1215581078) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (16720397/16777216:ℚ) (9946375645106,9946375645109) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (16196109/16777216:ℚ) (9456610118762,9456610118768) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw66,pw165,![pw435,pw436,pw437,pw438]⟩

private def shift_100101010101111 : Fin 3 → ℚ := ![(8344049/8388608:ℚ), (168845/131072:ℚ), (-68601/65536:ℚ)]

private def mixed_100101010101111 : ℚ := (-21965/1024:ℚ)

private def form_100101010101111 : CornerBilinear := cornerBilinearOf 0 shift_100101010101111 mixed_100101010101111

private theorem check_100101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101111) (cross:=mixed_100101010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101111) (ps:=profiles) box_100101010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt109 pt108 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw227,pw17,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_10010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_split box_10010101010111 false check_100101010101110 check_100101010101111

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 true check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw439 := cornerPower qLo qHi (165435/4194304:ℚ) (59519753470,59519753475) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (34363/4194304:ℚ) (4930223929,4930223932) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (4291013/4194304:ℚ) (10367905042500,10367905042505) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (3897797/4194304:ℚ) (8902945281460,8902945281470) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw165,pw48,![pw439,pw440,pw441,pw442]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(16383553/16777216:ℚ), (252653/524288:ℚ), (-232349/524288:ℚ)]

private def mixed_100101010110 : ℚ := (-155911/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt94 pt98 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw52,pw146] (by decide +kernel) (gx:=gap15Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def pw443 := cornerPower qLo qHi (841483/16777216:ℚ) (87109310497,87109310503) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (55051/16777216:ℚ) (1156178722,1156178725) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (16984309/16777216:ℚ) (10196348220412,10196348220417) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (15673589/16777216:ℚ) (8977637660316,8977637660325) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw226,pw48,![pw443,pw444,pw445,pw446]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(1017933/1048576:ℚ), (39007/131072:ℚ), (-125897/262144:ℚ)]

private def mixed_1001010101110 : ℚ := (-43839/4096:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt111 pt102 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw227,pw18,pw146] (by decide +kernel) (gx:=gap17Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def pw447 := cornerPower qLo qHi (1053295/16777216:ℚ) (124338559391,124338559397) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (4719/16777216:ℚ) (23550726,23550729) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (16772497/16777216:ℚ) (9995542274293,9995542274296) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (15723921/16777216:ℚ) (9023374308083,9023374308092) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw66,pw48,![pw447,pw448,pw449,pw450]⟩

private def shift_1001010101111 : Fin 3 → ℚ := ![(8279689/8388608:ℚ), (1369/1024:ℚ), (-52511/65536:ℚ)]

private def mixed_1001010101111 : ℚ := (-63993/2048:ℚ)

private def form_1001010101111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101111 mixed_1001010101111

private theorem check_1001010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111) (cross:=mixed_1001010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111) (ps:=profiles) box_1001010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt112 pt110 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw227,pw18,pw146] (by decide +kernel) (gx:=gap18Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def pw451 := cornerPower qLo qHi (529787/8388608:ℚ) (125515409692,125515409699) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (5499/8388608:ℚ) (90036908,90036911) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (8907397/8388608:ℚ) (10997793559923,10997793559933) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (7334533/8388608:ℚ) (8082934416066,8082934416081) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw48,pw13,![pw451,pw452,pw453,pw454]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(8684307/8388608:ℚ), (125109/131072:ℚ), (-979155/1048576:ℚ)]

private def mixed_1001010110 : ℚ := (-324303/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt92 pt94 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw228,pw16,pw29] (by decide +kernel) (gx:=gap13Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw455 := cornerPower qLo qHi (3787633/33554432:ℚ) (315090316414,315090316424) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (406671/33554432:ℚ) (9170832622,9170832626) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (33961103/33554432:ℚ) (10192773133093,10192773133097) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (29766799/33554432:ℚ) (8270919735405,8270919735418) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw66,pw13,![pw455,pw456,pw457,pw458]⟩

private def shift_1001010111 : Fin 3 → ℚ := ![(16351669/16777216:ℚ), (-16073/1048576:ℚ), (-632467/1048576:ℚ)]

private def mixed_1001010111 : ℚ := (-150959/32768:ℚ)

private def form_1001010111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111 mixed_1001010111

private theorem check_1001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111) (cross:=mixed_1001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111) (ps:=profiles) box_1001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt114 pt113 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw227,pw52,pw29] (by decide +kernel) (gx:=gap14Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw459 := cornerPower qLo qHi (3907471/33554432:ℚ) (331036762374,331036762385) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (286833/33554432:ℚ) (5273587089,5273587092) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (38035569/33554432:ℚ) (12197909297587,12197909297606) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (25452657/33554432:ℚ) (6453241610423,6453241610445) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw13,pw56,![pw459,pw460,pw461,pw462]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(1260389/1048576:ℚ), (3127153/2097152:ℚ), (-1542085/1048576:ℚ)]

private def mixed_10010110 : ℚ := (-2048083/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt90 pt92 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw110,pw345,pw102] (by decide +kernel) (gx:=gap9Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw463 := cornerPower qLo qHi (6556533/33554432:ℚ) (751868171012,751868171028) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (1832075/33554432:ℚ) (99654938394,99654938400) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (35386507/33554432:ℚ) (10879108385179,10879108385188) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (26997899/33554432:ℚ) (7085132268179,7085132268199) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw66,pw56,![pw463,pw464,pw465,pw466]⟩

private def shift_10010111 : Fin 3 → ℚ := ![(15758483/16777216:ℚ), (-320147/524288:ℚ), (-167937/524288:ℚ)]

private def mixed_10010111 : ℚ := (364339/262144:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 0 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt116 pt115 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw179,pw185,pw15] (by decide +kernel) (gx:=gap10Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def pw467 := cornerPower qLo qHi (744141/2097152:ℚ) (1935561670291,1935561670315) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (304435/2097152:ℚ) (469447395507,469447395520) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (2401587/2097152:ℚ) (12396646878332,12396646878353) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (1353011/2097152:ℚ) (4992709937474,4992709937500) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw66,pw19,![pw467,pw468,pw469,pw470]⟩

private def shift_10011 : Fin 3 → ℚ := ![(7785203/8388608:ℚ), (1746895/4194304:ℚ), (-1155419/4194304:ℚ)]

private def mixed_10011 : ℚ := (-1510487/1048576:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 0 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt88 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw180,pw346,pw76] (by decide +kernel) (gx:=gap32Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw471 := cornerPower qLo qHi (1150787/33554432:ℚ) (47689013685,47689013689) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (65958077/33554432:ℚ) (29188728158981,29188728159195) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw471,pw471,pw472,pw471]⟩

private def pw473 := cornerPower qLo qHi (10920147/16777216:ℚ) (5063118667372,5063118667398) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (5857069/16777216:ℚ) (1886294259223,1886294259247) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (22634285/16777216:ℚ) (16073832360013,16073832360068) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw473,pw474,pw475,pw474]⟩

private def pw476 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(7402499/8388608:ℚ), (5544533/16777216:ℚ), (-772715/4194304:ℚ)]

private def mixed_101 : ℚ := (-1182103/2097152:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt119 pt118 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw358,pw120,pw476,pw358] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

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

private def pt121 : CornerPoint qLo qHi := ⟨pw267,pw66,![pw289,pw288,pw290,pw291]⟩

private def pt122 : CornerPoint qLo qHi := ⟨pw267,pw267,![pw295,pw294,pw296,pw296]⟩

private def shift_1100000000000000 : Fin 3 → ℚ := ![(16475911/16777216:ℚ), (-11807/131072:ℚ), (-12561/131072:ℚ)]

private def mixed_1100000000000000 : ℚ := (-11967/512:ℚ)

private def form_1100000000000000 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000000 mixed_1100000000000000

private theorem check_1100000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000000) (cross:=mixed_1100000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000000) (ps:=profiles) box_1100000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt107 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap35Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def pt123 : CornerPoint qLo qHi := ⟨pw267,pw226,![pw285,pw284,pw286,pw287]⟩

private def shift_1100000000000001 : Fin 3 → ℚ := ![(8256503/8388608:ℚ), (-9793/65536:ℚ), (-6207/16384:ℚ)]

private def mixed_1100000000000001 : ℚ := (-16155/1024:ℚ)

private def form_1100000000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000001 mixed_1100000000000001

private theorem check_1100000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001) (cross:=mixed_1100000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001) (ps:=profiles) box_1100000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt108 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_110000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def pt124 : CornerPoint qLo qHi := ⟨pw226,pw226,![pw278,pw277,pw279,pw279]⟩

private def shift_110000000000001 : Fin 3 → ℚ := ![(4125149/4194304:ℚ), (-9123/32768:ℚ), (-33719/262144:ℚ)]

private def mixed_110000000000001 : ℚ := (-68587/2048:ℚ)

private def form_110000000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000000001 mixed_110000000000001

private theorem check_110000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001) (cross:=mixed_110000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001) (ps:=profiles) box_110000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt123 pt79 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw227,pw17,pw17] (by decide +kernel) (gx:=gap36Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_11000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pt125 : CornerPoint qLo qHi := ⟨pw226,pw165,![pw264,pw263,pw265,pw266]⟩

private def shift_11000000000001 : Fin 3 → ℚ := ![(8344049/8388608:ℚ), (-134301/131072:ℚ), (-68601/65536:ℚ)]

private def mixed_11000000000001 : ℚ := (111627/4096:ℚ)

private def form_11000000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000000001 mixed_11000000000001

private theorem check_11000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001) (cross:=mixed_11000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001) (ps:=profiles) box_11000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt110 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw227,pw17,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pt126 : CornerPoint qLo qHi := ⟨pw165,pw165,![pw253,pw252,pw254,pw254]⟩

private def shift_1100000000001 : Fin 3 → ℚ := ![(4149625/4194304:ℚ), (-21361/32768:ℚ), (-196169/262144:ℚ)]

private def mixed_1100000000001 : ℚ := (14667/2048:ℚ)

private def form_1100000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000001 mixed_1100000000001

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001) (cross:=mixed_1100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001) (ps:=profiles) box_1100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt125 pt80 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw227,pw17,pw18] (by decide +kernel) (gx:=gap27Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw477 := cornerPower qLo qHi (1128889/16777216:ℚ) (138776245593,138776245600) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (181831/16777216:ℚ) (7681858753,7681858756) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (16696903/16777216:ℚ) (9924233704801,9924233704804) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (15910471/16777216:ℚ) (9193638888953,9193638888961) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw226,pw48,![pw477,pw478,pw479,pw480]⟩

private def shift_1100000000010 : Fin 3 → ℚ := ![(8279689/8388608:ℚ), (-50413/65536:ℚ), (-52511/65536:ℚ)]

private def mixed_1100000000010 : ℚ := (9769/512:ℚ)

private def form_1100000000010 : CornerBilinear := cornerBilinearOf 0 shift_1100000000010 mixed_1100000000010

private theorem check_1100000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010) (cross:=mixed_1100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010) (ps:=profiles) box_1100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt113 pt125 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw227,pw17,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def pt128 : CornerPoint qLo qHi := ⟨pw165,pw48,![pw241,pw240,pw242,pw243]⟩

private def shift_1100000000011 : Fin 3 → ℚ := ![(8278123/8388608:ℚ), (-24815/32768:ℚ), (-87521/131072:ℚ)]

private def mixed_1100000000011 : ℚ := (21575/2048:ℚ)

private def form_1100000000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000000011 mixed_1100000000011

private theorem check_1100000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011) (cross:=mixed_1100000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011) (ps:=profiles) box_1100000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt127 pt126 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw227,pw17,pw17] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def pt129 : CornerPoint qLo qHi := ⟨pw48,pw165,![pw249,pw248,pw250,pw251]⟩

private def shift_110000000010 : Fin 3 → ℚ := ![(4132911/4194304:ℚ), (-34365/65536:ℚ), (-47231/65536:ℚ)]

private def mixed_110000000010 : ℚ := (51423/8192:ℚ)

private def form_110000000010 : CornerBilinear := cornerBilinearOf 0 shift_110000000010 mixed_110000000010

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010) (cross:=mixed_110000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010) (ps:=profiles) box_110000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt126 pt81 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw227,pw17,pw18] (by decide +kernel) (gx:=gap28Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pt130 : CornerPoint qLo qHi := ⟨pw48,pw48,![pw234,pw233,pw235,pw235]⟩

private def shift_110000000011 : Fin 3 → ℚ := ![(16374115/16777216:ℚ), (-214909/524288:ℚ), (-220319/524288:ℚ)]

private def mixed_110000000011 : ℚ := (42835/16384:ℚ)

private def form_110000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000011 mixed_110000000011

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011) (cross:=mixed_110000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011) (ps:=profiles) box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt128 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw227,pw17,pw17] (by decide +kernel) (gx:=gap28Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def pw481 := cornerPower qLo qHi (1077329/8388608:ℚ) (386595743742,386595743753) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (233391/8388608:ℚ) (34231280740,34231280744) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (8359855/8388608:ℚ) (9945727922906,9945727922910) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (7573423/8388608:ℚ) (8504158237249,8504158237261) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw165,pw13,![pw481,pw482,pw483,pw484]⟩

private def shift_11000000010 : Fin 3 → ℚ := ![(16351669/16777216:ℚ), (167467/524288:ℚ), (-632467/1048576:ℚ)]

private def mixed_11000000010 : ℚ := (-82431/32768:ℚ)

private def form_11000000010 : CornerBilinear := cornerBilinearOf 0 shift_11000000010 mixed_11000000010

private theorem check_11000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010) (cross:=mixed_11000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010) (ps:=profiles) box_11000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt115 pt128 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw227,pw18,pw146] (by decide +kernel) (gx:=gap25Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def pt132 : CornerPoint qLo qHi := ⟨pw48,pw13,![pw215,pw214,pw216,pw217]⟩

private def shift_11000000011 : Fin 3 → ℚ := ![(17135135/16777216:ℚ), (-615999/524288:ℚ), (-600829/524288:ℚ)]

private def mixed_11000000011 : ℚ := (60845/4096:ℚ)

private def form_11000000011 : CornerBilinear := cornerBilinearOf 0 shift_11000000011 mixed_11000000011

private theorem check_11000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000011) (cross:=mixed_11000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000011) (ps:=profiles) box_11000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt131 pt130 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw179,pw17,pw146] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pt133 : CornerPoint qLo qHi := ⟨pw13,pw48,![pw198,pw197,pw199,pw200]⟩

private def shift_1100000010 : Fin 3 → ℚ := ![(16288095/16777216:ℚ), (-306291/1048576:ℚ), (-200319/524288:ℚ)]

private def mixed_1100000010 : ℚ := (93833/65536:ℚ)

private def form_1100000010 : CornerBilinear := cornerBilinearOf 0 shift_1100000010 mixed_1100000010

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010) (cross:=mixed_1100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010) (ps:=profiles) box_1100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt130 pt82 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw179,pw146,pw18] (by decide +kernel) (gx:=gap29Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pt134 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw191,pw190,pw192,pw192]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(4043341/4194304:ℚ), (-270227/1048576:ℚ), (-285907/1048576:ℚ)]

private def mixed_1100000011 : ℚ := (57769/65536:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw166,pw228,pw17,pw17] (by decide +kernel) (gx:=gap29Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half false false

private def pw485 := cornerPower qLo qHi (1794627/8388608:ℚ) (868011991153,868011991170) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (564669/8388608:ℚ) (138863739889,138863739896) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (8691133/8388608:ℚ) (10577597049786,10577597049793) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (6856125/8388608:ℚ) (7263393544529,7263393544548) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw165,pw56,![pw485,pw486,pw487,pw488]⟩

private def shift_1100000100 : Fin 3 → ℚ := ![(15758483/16777216:ℚ), (102897/524288:ℚ), (-167937/524288:ℚ)]

private def mixed_1100000100 : ℚ := (-25073/16384:ℚ)

private def form_1100000100 : CornerBilinear := cornerBilinearOf 0 shift_1100000100 mixed_1100000100

private theorem check_1100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000100) (cross:=mixed_1100000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000100) (ps:=profiles) box_1100000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt117 pt131 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw228,pw52,pw15] (by decide +kernel) (gx:=gap25Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1100000101 : RayRectangle := box_110000010.half false true

private def pw489 := cornerPower qLo qHi (7788429/33554432:ℚ) (987775486059,987775486077) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (2697331/33554432:ℚ) (183974763308,183974763316) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (34154611/33554432:ℚ) (10284977413780,10284977413785) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (27863155/33554432:ℚ) (7448390882314,7448390882332) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw48,pw56,![pw489,pw490,pw491,pw492]⟩

private def shift_1100000101 : Fin 3 → ℚ := ![(15060705/16777216:ℚ), (800675/524288:ℚ), (-164443/1048576:ℚ)]

private def mixed_1100000101 : ℚ := (-221577/32768:ℚ)

private def form_1100000101 : CornerBilinear := cornerBilinearOf 0 shift_1100000101 mixed_1100000101

private theorem check_1100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000101) (cross:=mixed_1100000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000101) (ps:=profiles) box_1100000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt135 pt132 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw228,pw52,pw29] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_110000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_split box_110000010 false check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw493 := cornerPower qLo qHi (8654729/33554432:ℚ) (1167495581798,1167495581817) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (3928183/33554432:ℚ) (333822202181,333822202192) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (33288311/33554432:ℚ) (9874588159067,9874588159071) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (29094007/33554432:ℚ) (7976591549188,7976591549203) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw13,pw56,![pw493,pw494,pw495,pw496]⟩

private def shift_110000011 : Fin 3 → ℚ := ![(17153709/16777216:ℚ), (-245827/524288:ℚ), (-1552159/2097152:ℚ)]

private def mixed_110000011 : ℚ := (336965/131072:ℚ)

private def form_110000011 : CornerBilinear := cornerBilinearOf 0 shift_110000011 mixed_110000011

private theorem check_110000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000011) (cross:=mixed_110000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000011) (ps:=profiles) box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt136 pt134 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw110,pw18,pw146] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pt138 : CornerPoint qLo qHi := ⟨pw56,pw48,![pw194,pw193,pw195,pw196]⟩

private def shift_110000100 : Fin 3 → ℚ := ![(8027957/8388608:ℚ), (-380401/2097152:ℚ), (-280059/1048576:ℚ)]

private def mixed_110000100 : ℚ := (67087/131072:ℚ)

private def form_110000100 : CornerBilinear := cornerBilinearOf 0 shift_110000100 mixed_110000100

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100) (cross:=mixed_110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100) (ps:=profiles) box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt133 pt83 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw110,pw29,pw38] (by decide +kernel) (gx:=gap30Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pt139 : CornerPoint qLo qHi := ⟨pw56,pw13,![pw143,pw142,pw144,pw145]⟩

private def shift_110000101 : Fin 3 → ℚ := ![(7994109/8388608:ℚ), (-88827/524288:ℚ), (-212363/1048576:ℚ)]

private def mixed_110000101 : ℚ := (20997/65536:ℚ)

private def form_110000101 : CornerBilinear := cornerBilinearOf 0 shift_110000101 mixed_110000101

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101) (cross:=mixed_110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101) (ps:=profiles) box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt134 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw201,pw146,pw52] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def box_110000110 : RayRectangle := box_11000011.half false false

private def pt140 : CornerPoint qLo qHi := ⟨pw156,pw13,![pw187,pw186,pw188,pw189]⟩

private def pt141 : CornerPoint qLo qHi := ⟨pw156,pw56,![pw162,pw161,pw163,pw164]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw110.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000110 : Fin 3 → ℚ := ![(17685803/16777216:ℚ), (-757701/1048576:ℚ), (-2104479/2097152:ℚ)]

private def mixed_110000110 : ℚ := (613125/131072:ℚ)

private def form_110000110 : CornerBilinear := cornerBilinearOf 0 shift_110000110 mixed_110000110

private theorem check_110000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000110) (cross:=mixed_110000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000110) (ps:=profiles) box_110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt137 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw166,pw17,pw17] (by decide +kernel) (gx:=gap39Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_110000111 : RayRectangle := box_11000011.half false true

private def pt142 : CornerPoint qLo qHi := ⟨pw56,pw56,![pw135,pw134,pw136,pw136]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw166.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000111 : Fin 3 → ℚ := ![(3981833/4194304:ℚ), (-21443/131072:ℚ), (-24969/131072:ℚ)]

private def mixed_110000111 : ℚ := (175/512:ℚ)

private def form_110000111 : CornerBilinear := cornerBilinearOf 0 shift_110000111 mixed_110000111

private theorem check_110000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000111) (cross:=mixed_110000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000111) (ps:=profiles) box_110000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt141 pt139 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw180,pw17,pw18] (by decide +kernel) (gx:=gap40Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_split box_11000011 false check_110000110 check_110000111

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half false false

private def pw497 := cornerPower qLo qHi (13087021/33554432:ℚ) (2248507924477,2248507924502) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (5787347/33554432:ℚ) (616943066021,616943066036) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (37244627/33554432:ℚ) (11798330968929,11798330968945) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (22564563/33554432:ℚ) (5331808752807,5331808752832) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw48,pw19,![pw497,pw498,pw499,pw500]⟩

private def shift_11000100 : Fin 3 → ℚ := ![(7785203/8388608:ℚ), (-234451/1048576:ℚ), (-1155419/4194304:ℚ)]

private def mixed_11000100 : ℚ := (51131/262144:ℚ)

private def form_11000100 : CornerBilinear := cornerBilinearOf 0 shift_11000100 mixed_11000100

private theorem check_11000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000100) (cross:=mixed_11000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000100) (ps:=profiles) box_11000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt118 pt136 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw166,pw185,pw51] (by decide +kernel) (gx:=gap24Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_11000101 : RayRectangle := box_1100010.half false true

private def pw501 := cornerPower qLo qHi (3537677/8388608:ℚ) (2544977115257,2544977115284) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (1705203/8388608:ℚ) (800465380710,800465380727) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (9045235/8388608:ℚ) (11268750158384,11268750158396) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (5899507/8388608:ℚ) (5724007025984,5724007026009) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw501,pw502,pw503,pw504]⟩

private def shift_11000101 : Fin 3 → ℚ := ![(3739073/4194304:ℚ), (379663/1048576:ℚ), (-906901/4194304:ℚ)]

private def mixed_11000101 : ℚ := (-197387/262144:ℚ)

private def form_11000101 : CornerBilinear := cornerBilinearOf 0 shift_11000101 mixed_11000101

private theorem check_11000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000101) (cross:=mixed_11000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000101) (ps:=profiles) box_11000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt143 pt137 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw180,pw16,pw102] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_split box_1100010 false check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def pw505 := cornerPower qLo qHi (5728969/16777216:ℚ) (1821325936750,1821325936774) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (2659639/16777216:ℚ) (539750344731,539750344745) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (17339703/16777216:ℚ) (10536574693855,10536574693861) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (13145399/16777216:ℚ) (6793277688448,6793277688468) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw13,pw87,![pw505,pw506,pw507,pw508]⟩

private def pw509 := cornerPower qLo qHi (3315481/8388608:ℚ) (2296322583790,2296322583815) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (1927399/8388608:ℚ) (971975889314,971975889333) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (8218855/8388608:ℚ) (9681168540945,9681168540950) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (7170279/8388608:ℚ) (7797918833757,7797918833773) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw56,pw87,![pw509,pw510,pw511,pw512]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw64.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000110 : Fin 3 → ℚ := ![(7626287/8388608:ℚ), (573483/2097152:ℚ), (-306309/1048576:ℚ)]

private def mixed_11000110 : ℚ := (-93439/262144:ℚ)

private def form_11000110 : CornerBilinear := cornerBilinearOf 0 shift_11000110 mixed_11000110

private theorem check_11000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000110) (cross:=mixed_11000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000110) (ps:=profiles) box_11000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt145 pt142 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw64,pw52,pw146] (by decide +kernel) (gx:=gap30Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_11000111 : RayRectangle := box_1100011.half true true

private def pw513 := cornerPower qLo qHi (8027907/16777216:ℚ) (3109035396149,3109035396176) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (4555005/16777216:ℚ) (1266324583924,1266324583945) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (17137917/16777216:ℚ) (10342894725940,10342894725945) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (12943613/16777216:ℚ) (6628743102538,6628743102559) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw56,pw19,![pw513,pw514,pw515,pw516]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw96.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000111 : Fin 3 → ℚ := ![(7449107/8388608:ℚ), (298263/1048576:ℚ), (-247249/1048576:ℚ)]

private def mixed_11000111 : ℚ := (-395/1024:ℚ)

private def form_11000111 : CornerBilinear := cornerBilinearOf 0 shift_11000111 mixed_11000111

private theorem check_11000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000111) (cross:=mixed_11000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000111) (ps:=profiles) box_11000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt144 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw155,pw38,pw102] (by decide +kernel) (gx:=gap30Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_split box_1100011 true check_11000110 check_11000111

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pt148 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw139,pw138,pw140,pw141]⟩

private def shift_1100100 : Fin 3 → ℚ := ![(15773191/16777216:ℚ), (-478079/4194304:ℚ), (-177541/1048576:ℚ)]

private def mixed_1100100 : ℚ := (40411/262144:ℚ)

private def form_1100100 : CornerBilinear := cornerBilinearOf 0 shift_1100100 mixed_1100100

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100) (cross:=mixed_1100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100) (ps:=profiles) box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt139 pt84 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw64,pw15,pw86] (by decide +kernel) (gx:=gap31Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pt149 : CornerPoint qLo qHi := ⟨pw19,pw56,![pw61,pw60,pw62,pw63]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(980535/1048576:ℚ), (-111851/1048576:ℚ), (-270451/2097152:ℚ)]

private def mixed_1100101 : ℚ := (50147/524288:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 0 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt142 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw137,pw146,pw16] (by decide +kernel) (gx:=gap31Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw517 := cornerPower qLo qHi (17155797/33554432:ℚ) (3453334292104,3453334292131) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (12204331/33554432:ℚ) (2012924786917,2012924786942) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (28981547/33554432:ℚ) (7927778116439,7927778116455) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (33175851/33554432:ℚ) (9821766169027,9821766169031) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw19,pw87,![pw517,pw518,pw519,pw520]⟩

private def shift_1100110 : Fin 3 → ℚ := ![(4510433/4194304:ℚ), (-102637/262144:ℚ), (-1447037/2097152:ℚ)]

private def mixed_1100110 : ℚ := (647541/524288:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt146 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw96,pw17,pw52] (by decide +kernel) (gx:=gap31Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pt151 : CornerPoint qLo qHi := ⟨pw87,pw87,![pw127,pw126,pw128,pw128]⟩

private def pw521 := cornerPower qLo qHi (8862503/16777216:ℚ) (3636689685295,3636689685323) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (5817561/16777216:ℚ) (1866167461822,1866167461846) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (16303321/16777216:ℚ) (9556019288361,9556019288367) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (14206169/16777216:ℚ) (7682413557725,7682413557741) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw87,pw19,![pw521,pw522,pw523,pw524]⟩

private def shift_11001110 : Fin 3 → ℚ := ![(7539485/8388608:ℚ), (126537/524288:ℚ), (-164411/524288:ℚ)]

private def mixed_11001110 : ℚ := (-19547/262144:ℚ)

private def form_11001110 : CornerBilinear := cornerBilinearOf 0 shift_11001110 mixed_11001110

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001110) (cross:=mixed_11001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001110) (ps:=profiles) box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt147 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw96,pw18,pw29] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pt153 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw54,pw53,pw55,pw55]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(22253377/16777216:ℚ), (-1885321/2097152:ℚ), (-1227265/1048576:ℚ)]

private def mixed_11001111 : ℚ := (579415/262144:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 0 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt152 pt150 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw101,pw17,pw17] (by decide +kernel) (gx:=gap42Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pt154 : CornerPoint qLo qHi := ⟨pw0,pw56,![pw58,pw57,pw57,pw59]⟩

private def shift_11010 : Fin 3 → ℚ := ![(15372723/16777216:ℚ), (-277845/4194304:ℚ), (-27887/262144:ℚ)]

private def mixed_11010 : ℚ := (82597/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt149 pt86 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw74,pw76,pw77] (by decide +kernel) (gx:=gap33Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pt155 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw21,pw20,pw20,pw22]⟩

private def shift_11011 : Fin 3 → ℚ := ![(953785/1048576:ℚ), (-518297/8388608:ℚ), (-334029/4194304:ℚ)]

private def mixed_11011 : ℚ := (11301/524288:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw50,pw29,pw65] (by decide +kernel) (gx:=gap33Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw525 := cornerPower qLo qHi (24077101/33554432:ℚ) (5909278732911,5909278732935) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (13671635/33554432:ℚ) (2409774838693,2409774838719) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (43031763/33554432:ℚ) (14833312842799,14833312842841) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw525,pw526,pw527,pw526]⟩

private def pw528 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(7402499/8388608:ℚ), (-154945/2097152:ℚ), (-772715/4194304:ℚ)]

private def mixed_111000 : ℚ := (7645/1048576:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt120 pt144 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw101,pw528,pw75] (by decide +kernel) (gx:=gap23Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw529 := cornerPower qLo qHi (6570781/8388608:ℚ) (6790135159363,6790135159384) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (3914979/8388608:ℚ) (2988409279106,2988409279133) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (10206435/8388608:ℚ) (13646262501142,13646262501174) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw56,pw0,![pw529,pw530,pw531,pw530]⟩

private def shift_111001 : Fin 3 → ℚ := ![(7078545/8388608:ℚ), (492963/2097152:ℚ), (-309217/2097152:ℚ)]

private def mixed_111001 : ℚ := (-300917/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt156 pt147 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw111,pw65,pw28] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw532 := cornerPower qLo qHi (21430347/33554432:ℚ) (4913319553160,4913319553187) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (12124085/33554432:ℚ) (1991987558777,1991987558801) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (37289909/33554432:ℚ) (11821074396636,11821074396652) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (20512693/33554432:ℚ) (4584060963268,4584060963295) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw56,pw3,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (11492647/16777216:ℚ) (5490234985669,5490234985694) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (7381721/16777216:ℚ) (2721837378369,2721837378396) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (17867481/16777216:ℚ) (11049390336830,11049390336840) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (11576025/16777216:ℚ) (5553499615689,5553499615714) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw87,pw3,![pw536,pw537,pw538,pw539]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw27.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100 : Fin 3 → ℚ := ![(1908229/2097152:ℚ), (99735/1048576:ℚ), (-1408719/4194304:ℚ)]

private def mixed_1110100 : ℚ := (114245/524288:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 0 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt158 pt152 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw111,pw16,pw102] (by decide +kernel) (gx:=gap41Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw540 := cornerPower qLo qHi (24397587/33554432:ℚ) (6034432159851,6034432159875) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (17545453/33554432:ℚ) (3578473860806,3578473860834) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (34322669/33554432:ℚ) (10365303447904,10365303447910) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (25934061/33554432:ℚ) (6647761104158,6647761104179) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw540,pw541,pw542,pw543]⟩

private def shift_1110101 : Fin 3 → ℚ := ![(16082345/16777216:ℚ), (-72701/2097152:ℚ), (-227943/524288:ℚ)]

private def mixed_1110101 : ℚ := (31565/65536:ℚ)

private def form_1110101 : CornerBilinear := cornerBilinearOf 0 shift_1110101 mixed_1110101

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101) (cross:=mixed_1110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101) (ps:=profiles) box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt159 pt153 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw133,pw38,pw29] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw544 := cornerPower qLo qHi (30152751/33554432:ℚ) (8441533818168,8441533818181) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (20178897/33554432:ℚ) (4466394910406,4466394910433) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (36956113/33554432:ℚ) (11653801410958,11653801410973) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw544,pw545,pw546,pw545]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011 : Fin 3 → ℚ := ![(10165279/16777216:ℚ), (3934225/4194304:ℚ), (121957/2097152:ℚ)]

private def mixed_111011 : ℚ := (-902387/1048576:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt157 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw49,pw86,pw28] (by decide +kernel) (gx:=gap31Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw547 := cornerPower qLo qHi (22109023/33554432:ℚ) (5162213414667,5162213414693) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (15639713/33554432:ℚ) (2982300962072,2982300962099) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (32416929/33554432:ℚ) (9468046825647,9468046825653) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (28222625/33554432:ℚ) (7601269442848,7601269442865) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw19,pw39,![pw547,pw548,pw549,pw550]⟩

private def pt163 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw24,pw23,pw25,pw26]⟩

private def pw551 := cornerPower qLo qHi (13015629/16777216:ℚ) (6687293422549,6687293422570) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (10053043/16777216:ℚ) (4440878658647,4440878658674) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (14247347/16777216:ℚ) (7717737798126,7717737798143) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (16344499/16777216:ℚ) (9594302271842,9594302271848) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw3,pw39,![pw551,pw552,pw553,pw554]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw27.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111000 : Fin 3 → ℚ := ![(21188013/16777216:ℚ), (-566899/1048576:ℚ), (-818959/1048576:ℚ)]

private def mixed_1111000 : ℚ := (507933/524288:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt162 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw49,pw146,pw52] (by decide +kernel) (gx:=gap43Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pt165 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw11,pw10,pw12,pw12]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw49.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111001 : Fin 3 → ℚ := ![(14819413/16777216:ℚ), (-19987/524288:ℚ), (-182099/1048576:ℚ)]

private def mixed_1111001 : ℚ := (86393/524288:ℚ)

private def form_1111001 : CornerBilinear := cornerBilinearOf 0 shift_1111001 mixed_1111001

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111001) (cross:=mixed_1111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111001) (ps:=profiles) box_1111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt160 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw50,pw18,pw17] (by decide +kernel) (gx:=gap43Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw8,pw7,pw7,pw9]⟩

private def shift_111101 : Fin 3 → ℚ := ![(468419/524288:ℚ), (-207461/4194304:ℚ), (-60573/1048576:ℚ)]

private def mixed_111101 : ℚ := (3859/524288:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt165 pt155 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw28,pw29,pw30] (by decide +kernel) (gx:=gap44Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw555 := cornerPower qLo qHi (6610457/8388608:ℚ) (6855234108958,6855234108979) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (4923879/8388608:ℚ) (4298009482731,4298009482758) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (8069607/8388608:ℚ) (9404011877462,9404011877469) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (7021031/8388608:ℚ) (7542230796427,7542230796445) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw39,pw3,![pw555,pw556,pw557,pw558]⟩

private def pw559 := cornerPower qLo qHi (15909019/16777216:ℚ) (9192309113168,9192309113176) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (11353957/16777216:ℚ) (5385595201083,5385595201109) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (17645413/16777216:ℚ) (10832522260449,10832522260458) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw39,pw0,![pw559,pw560,pw561,pw560]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(22369533/16777216:ℚ), (-1083951/2097152:ℚ), (-769169/1048576:ℚ)]

private def mixed_1111100 : ℚ := (189477/262144:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 0 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt161 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw50,pw16,pw51] (by decide +kernel) (gx:=gap45Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw562 := cornerPower qLo qHi (16504711/16777216:ℚ) (9743787219138,9743787219143) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (12855417/16777216:ℚ) (6557297360911,6557297360933) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (17049721/16777216:ℚ) (10258658810886,10258658810891) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw562,pw563,pw564,pw563]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(12212639/8388608:ℚ), (-373775/524288:ℚ), (-4182991/4194304:ℚ)]

private def mixed_1111101 : ℚ := (600217/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 0 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt168 pt165 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw28,pw52,pw29] (by decide +kernel) (gx:=gap46Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def pt170 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw2,pw1,pw1,pw1]⟩

private def shift_111111 : Fin 3 → ℚ := ![(19606015/16777216:ℚ), (-1383779/4194304:ℚ), (-1781161/4194304:ℚ)]

private def mixed_111111 : ℚ := (24989/65536:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 0 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt169 pt166 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw15,pw18,pw18] (by decide +kernel) (gx:=gap44Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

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

def weights : Fin 7 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)]]

def coeffs : Fin 7 → Fin 3 → ℚ := ![![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)], ![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)], ![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)], ![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)], ![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)], ![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)], ![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 7, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip100101Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 7 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)]]
      let A : Fin 7 → Fin 3 → ℚ := ![![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)], ![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)], ![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)], ![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)], ![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)], ![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)], ![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 7,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip100101Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

