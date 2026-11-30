-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:45:37.300889+00:00
-- url     : https://prove2.me/submissions/efa5808e-828a-41ed-9b12-cebc6b5bb817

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

namespace HlawkaSeamThinStrip111101Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)],![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)],![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)],![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)],![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)],![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)],![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]⟩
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (109459/1048576:ℚ) (278355320628,278355320637) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1987693/1048576:ℚ) (27556393367023,27556393367214) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (507659/33554432:ℚ) (13034261797,13034261801) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16269557/33554432:ℚ) (3174890411052,3174890411079) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (50839307/33554432:ℚ) (19319952570357,19319952570445) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (4857257/16777216:ℚ) (1402067808994,1402067809015) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3531351/16777216:ℚ) (845922640891,845922640909) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28697175/16777216:ℚ) (23414520572836,23414520572973) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw13 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw13.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(1176197/2097152:ℚ), (2445785/8388608:ℚ), (3228097/16777216:ℚ)]

private def mixed_00 : ℚ := (-5528425/16777216:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 1 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw13,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def pw17 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (5231141/33554432:ℚ) (525644379358,525644379372) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (28323291/33554432:ℚ) (7644286741935,7644286741951) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (38785573/33554432:ℚ) (12581324044948,12581324044971) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (2945179/33554432:ℚ) (211479405964,211479405973) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (13832037/33554432:ℚ) (2454739375286,2454739375312) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (19722395/33554432:ℚ) (4307309963289,4307309963316) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (30609253/33554432:ℚ) (8644990027432,8644990027443) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw21,pw22,pw23,pw24]⟩

private def pw25 := cornerPower qLo qHi (9884329/33554432:ℚ) (1441111641865,1441111641886) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (23670103/33554432:ℚ) (5751741230624,5751741230649) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw25,pw26,pw25,pw26]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(3031007/4194304:ℚ), (6892887/16777216:ℚ), (724729/4194304:ℚ)]

private def mixed_010 : ℚ := (-553917/2097152:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw27,pw28,pw29] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half false true

private def pw30 := cornerPower qLo qHi (4510257/8388608:ℚ) (3739991861184,3739991861212) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (3878351/8388608:ℚ) (2944216506413,2944216506441) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (12266959/8388608:ℚ) (18263891865890,18263891865967) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw30,pw31,pw31,pw32]⟩

private def gap4Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(8620517/16777216:ℚ), (6892887/16777216:ℚ), (724729/4194304:ℚ)]

private def mixed_011 : ℚ := (-346841/2097152:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 1 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw37 := cornerPower qLo qHi (8654819/33554432:ℚ) (1167514824435,1167514824455) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (33288221/33554432:ℚ) (9874545844647,9874545844651) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (33820643/33554432:ℚ) (10126037735573,10126037735577) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (7329107/33554432:ℚ) (897050992507,897050992524) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (26225325/33554432:ℚ) (6766483520395,6766483520416) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (24106323/33554432:ℚ) (5920650116808,5920650116832) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (9448109/33554432:ℚ) (1341617517182,1341617517204) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (5381327/16777216:ℚ) (1649290492164,1649290492187) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (15590193/16777216:ℚ) (8902044771622,8902044771632) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (9575631/16777216:ℚ) (4111293013497,4111293013525) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (3007281/16777216:ℚ) (655771844580,655771844595) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap5Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(3145321/4194304:ℚ), (7350143/16777216:ℚ), (93861/524288:ℚ)]

private def mixed_10000 : ℚ := (-9869/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw50,pw51,pw14] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def box_100010 : RayRectangle := box_10001.half true false

private def pw52 := cornerPower qLo qHi (2253009/8388608:ℚ) (1244807384679,1244807384699) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (7184175/8388608:ℚ) (7821884940408,7821884940424) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (5398737/8388608:ℚ) (4973267011379,4973267011405) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1941295/8388608:ℚ) (983106182029,983106182048) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw48,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (11868933/33554432:ℚ) (1925953763221,1925953763246) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (25879803/33554432:ℚ) (6625730736802,6625730736823) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (7674629/33554432:ℚ) (964997995175,964997995194) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (21685499/33554432:ℚ) (5006359836887,5006359836914) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw17,pw48,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw60.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw60 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_100010 : Fin 3 → ℚ := ![(2916693/4194304:ℚ), (6892887/16777216:ℚ), (28137/524288:ℚ)]

private def mixed_100010 : ℚ := (-301675/1048576:ℚ)

private def form_100010 : CornerBilinear := cornerBilinearOf 1 shift_100010 mixed_100010

private theorem check_100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100010) (cross:=mixed_100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100010) (ps:=profiles) box_100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt6 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw27,pw34,pw34] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_100011 : RayRectangle := box_10001.half true true

private def box_1000110 : RayRectangle := box_100011.half false false

private def pw62 := cornerPower qLo qHi (5157227/16777216:ℚ) (1541764098756,1541764098779) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (13717141/16777216:ℚ) (7267500242942,7267500242961) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (7254379/16777216:ℚ) (2647792828474,2647792828501) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (7425685/16777216:ℚ) (2747575448596,2747575448623) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw48,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (12202305/33554432:ℚ) (2012395183334,2012395183358) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (29740735/33554432:ℚ) (8259444265457,8259444265470) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (12963519/33554432:ℚ) (2214969345357,2214969345382) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw66,pw67,pw66,pw68]⟩

private def pw69 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw69.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw70.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_1000110 : Fin 3 → ℚ := ![(3029119/4194304:ℚ), (1796357/4194304:ℚ), (18017/524288:ℚ)]

private def mixed_1000110 : ℚ := (-137233/524288:ℚ)

private def form_1000110 : CornerBilinear := cornerBilinearOf 1 shift_1000110 mixed_1000110

private theorem check_1000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000110) (cross:=mixed_1000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000110) (ps:=profiles) box_1000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt10 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw29,pw71,pw72] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1000111 : RayRectangle := box_100011.half false true

private def pw73 := cornerPower qLo qHi (13956293/33554432:ℚ) (2489781769777,2489781769804) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (27986747/33554432:ℚ) (7500823826401,7500823826418) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (5567685/33554432:ℚ) (580243126484,580243126498) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (19598139/33554432:ℚ) (4264377963522,4264377963550) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw73,pw74,pw75,pw76]⟩

private def gap9Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_1000111 : Fin 3 → ℚ := ![(1419667/2097152:ℚ), (6995643/16777216:ℚ), (153/32768:ℚ)]

private def mixed_1000111 : ℚ := (-199509/524288:ℚ)

private def form_1000111 : CornerBilinear := cornerBilinearOf 1 shift_1000111 mixed_1000111

private theorem check_1000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000111) (cross:=mixed_1000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000111) (ps:=profiles) box_1000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw77,pw71] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100011 :=
  adaptiveCornerCheck_split box_100011 false check_1000110 check_1000111

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_split box_10001 true check_100010 check_100011

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw79 := cornerPower qLo qHi (14942265/33554432:ℚ) (2774275872968,2774275872995) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (35389383/33554432:ℚ) (10880509822906,10880509822915) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (31719481/33554432:ℚ) (9147220810436,9147220810445) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw79,pw80,pw81,pw79]⟩

private def pw82 := cornerPower qLo qHi (8562969/16777216:ℚ) (3443812892670,3443812892698) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16602855/16777216:ℚ) (9835780619179,9835780619183) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (174361/16777216:ℚ) (7187710184,7187710188) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw82,pw83,pw82,pw84]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw69.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(6356611/8388608:ℚ), (10345849/16777216:ℚ), (-1122409/2097152:ℚ)]

private def mixed_10010 : ℚ := (-37919/1048576:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt16 pt10 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw86,pw87,pw72] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw88 := cornerPower qLo qHi (17220975/33554432:ℚ) (3474151851218,3474151851245) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (33110673/33554432:ℚ) (9791200222550,9791200222554) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (8832367/33554432:ℚ) (1205703086952,1205703086973) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (7944849/33554432:ℚ) (1019402360553,1019402360571) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(1410039/4194304:ℚ), (1702329/4194304:ℚ), (65031/524288:ℚ)]

private def mixed_100110 : ℚ := (672307/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt17 pt14 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw50,pw35,pw92] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw93 := cornerPower qLo qHi (13023303/33554432:ℚ) (2231181240953,2231181240979) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (28919737/33554432:ℚ) (7900996512284,7900996512299) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8828999/33554432:ℚ) (1204974458882,1204974458902) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (16336825/33554432:ℚ) (3195721169836,3195721169864) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw48,pw12,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (8643003/16777216:ℚ) (3494968443814,3494968443842) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16522821/16777216:ℚ) (9760738270632,9760738270636) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (2351547/16777216:ℚ) (444064976842,444064976854) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (6037061/16777216:ℚ) (1978992415409,1978992415434) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw48,pw3,![pw97,pw98,pw99,pw100]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw70.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110 : Fin 3 → ℚ := ![(520187/2097152:ℚ), (6439651/16777216:ℚ), (42973/262144:ℚ)]

private def mixed_1001110 : ℚ := (755967/524288:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw50,pw61,pw13] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def pw101 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (15087851/33554432:ℚ) (2817240002085,2817240002112) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (31049493/33554432:ℚ) (8842887269417,8842887269427) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (6699243/33554432:ℚ) (777971065347,777971065363) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (14272277/33554432:ℚ) (2579717621783,2579717621810) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw48,pw101,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (8082745/16777216:ℚ) (3142763345309,3142763345336) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (14985927/16777216:ℚ) (8361406350187,8361406350200) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1791289/16777216:ℚ) (288484820919,288484820929) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (8694471/16777216:ℚ) (3528012245436,3528012245463) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw17,pw101,![pw106,pw107,pw108,pw109]⟩

private def gap12Cap : ℚ := 4*(pw60.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw60 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw69.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_10011110 : Fin 3 → ℚ := ![(363365/524288:ℚ), (7239317/16777216:ℚ), (-112045/2097152:ℚ)]

private def mixed_10011110 : ℚ := (-144649/262144:ℚ)

private def form_10011110 : CornerBilinear := cornerBilinearOf 1 shift_10011110 mixed_10011110

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110) (cross:=mixed_10011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110) (ps:=profiles) box_10011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt15 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw29,pw110,pw35] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw111 := cornerPower qLo qHi (7800513/16777216:ℚ) (2970616941740,2970616941768) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (15268159/16777216:ℚ) (8612364024446,8612364024458) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2557633/16777216:ℚ) (507309724056,507309724069) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (7928127/16777216:ℚ) (3048011290304,3048011290332) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw60,pw101,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (4463889/8388608:ℚ) (3679234763774,3679234763801) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (8119023/8388608:ℚ) (9495449276755,9495449276761) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (793873/8388608:ℚ) (238284224032,238284224041) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (3400431/8388608:ℚ) (2390273248474,2390273248500) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw60,pw3,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw120.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw61.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_100111110 : Fin 3 → ℚ := ![(352263/524288:ℚ), (3797865/8388608:ℚ), (-213753/2097152:ℚ)]

private def mixed_100111110 : ℚ := (-56375/131072:ℚ)

private def form_100111110 : CornerBilinear := cornerBilinearOf 1 shift_100111110 mixed_100111110

private theorem check_100111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111110) (cross:=mixed_100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111110) (ps:=profiles) box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw50,pw121,pw13] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw122 := cornerPower qLo qHi (9271037/16777216:ℚ) (3905952905353,3905952905381) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (15894787/16777216:ℚ) (9179278871091,9179278871099) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (882429/16777216:ℚ) (93922440107,93922440113) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7506179/16777216:ℚ) (2794930716602,2794930716629) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw122,pw123,pw124,pw125]⟩

private def gap16Cap : ℚ := 4*(pw119.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw119 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_100111111 : Fin 3 → ℚ := ![(425137/524288:ℚ), (3870739/8388608:ℚ), (-34929/262144:ℚ)]

private def mixed_100111111 : ℚ := (-61027/65536:ℚ)

private def form_100111111 : CornerBilinear := cornerBilinearOf 1 shift_100111111 mixed_100111111

private theorem check_100111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111111) (cross:=mixed_100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111111) (ps:=profiles) box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw126,pw127,pw85] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_split box_10011111 false check_100111110 check_100111111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw128 := cornerPower qLo qHi (11124445/16777216:ℚ) (5214069865569,5214069865595) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (9847075/16777216:ℚ) (4297537027255,4297537027282) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (22429987/16777216:ℚ) (15844488936968,15844488937020) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw128,pw129,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(8620517/16777216:ℚ), (6892887/16777216:ℚ), (30585/1048576:ℚ)]

private def mixed_1010 : ℚ := (-67949/2097152:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt15 pt7 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw132,pw35,pw133] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half false false

private def pw134 := cornerPower qLo qHi (16596491/33554432:ℚ) (3276601925258,3276601925286) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (25346549/33554432:ℚ) (6410654149005,6410654149027) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (180725/33554432:ℚ) (2535977508,2535977511) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw134,pw135,pw136,pw135]⟩

private def pw137 := cornerPower qLo qHi (21533959/33554432:ℚ) (4951023615666,4951023615693) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (28797689/33554432:ℚ) (7848212733501,7848212733517) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (3631865/33554432:ℚ) (294800490383,294800490393) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (20409081/33554432:ℚ) (4547416005913,4547416005940) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_101100 : Fin 3 → ℚ := ![(1905793/4194304:ℚ), (462919/1048576:ℚ), (-391477/4194304:ℚ)]

private def mixed_101100 : ℚ := (-351687/1048576:ℚ)

private def form_101100 : CornerBilinear := cornerBilinearOf 1 shift_101100 mixed_101100

private theorem check_101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100) (cross:=mixed_101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100) (ps:=profiles) box_101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw126,pw141,pw142] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_101101 : RayRectangle := box_10110.half false true

private def pw143 := cornerPower qLo qHi (19026525/33554432:ℚ) (4068931989641,4068931989668) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (22916515/33554432:ℚ) (5464219298421,5464219298446) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (6139299/33554432:ℚ) (677457970824,677457970839) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (31305123/33554432:ℚ) (8958555401832,8958555401841) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (23399215/33554432:ℚ) (5647761305129,5647761305154) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (26932433/33554432:ℚ) (7057921264160,7057921264179) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (10155217/33554432:ℚ) (1504209339599,1504209339621) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw147,pw148,pw149,pw148]⟩

private def shift_101101 : Fin 3 → ℚ := ![(299873/1048576:ℚ), (8113005/16777216:ℚ), (-653971/2097152:ℚ)]

private def mixed_101101 : ℚ := (282389/524288:ℚ)

private def form_101101 : CornerBilinear := cornerBilinearOf 1 shift_101101 mixed_101101

private theorem check_101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101101) (cross:=mixed_101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101101) (ps:=profiles) box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw27,pw14,pw29] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def pw150 := cornerPower qLo qHi (26425469/33554432:ℚ) (6848513200836,6848513200856) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (23906179/33554432:ℚ) (5842928312008,5842928312032) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (40683395/33554432:ℚ) (13570927371597,13570927371628) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw150,pw151,pw151,pw152]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw13.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(1242533/2097152:ℚ), (5541857/16777216:ℚ), (-374497/4194304:ℚ)]

private def mixed_10111 : ℚ := (196111/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt26 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw153,pw34,pw154] (by decide +kernel) (gx:=gap17Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw155 := cornerPower qLo qHi (11251265/16777216:ℚ) (5308595289695,5308595289721) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (22303167/16777216:ℚ) (15702734519069,15702734519120) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw155,pw156,pw155,pw155]⟩

private def pw157 := cornerPower qLo qHi (6326843/8388608:ℚ) (6394956404426,6394956404448) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (10450373/8388608:ℚ) (14166801834960,14166801834996) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2132539/8388608:ℚ) (1140973425486,1140973425505) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw157,pw158,pw159,pw159]⟩

private def shift_1100 : Fin 3 → ℚ := ![(853263/1048576:ℚ), (24493/65536:ℚ), (-413995/8388608:ℚ)]

private def mixed_1100 : ℚ := (-621169/4194304:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 1 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt32 pt17 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw154,pw126,pw131] (by decide +kernel) (gx:=gap1Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw160 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (21119607/33554432:ℚ) (4800881716526,4800881716552) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (37600649/33554432:ℚ) (11977582839970,11977582839988) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (12730999/33554432:ℚ) (2152331897534,2152331897559) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (4342391/33554432:ℚ) (391309209745,391309209757) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw160,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (11430505/16777216:ℚ) (5443257778163,5443257778188) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (17929623/16777216:ℚ) (11110360947759,11110360947770) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3041897/16777216:ℚ) (667776010517,667776010532) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1152407/16777216:ℚ) (143386384054,143386384061) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw12,pw160,![pw165,pw166,pw167,pw168]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw13.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(7391999/4194304:ℚ), (7017003/8388608:ℚ), (-3092097/4194304:ℚ)]

private def mixed_110100 : ℚ := (-823183/524288:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt34 pt18 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw169,pw85,pw69] (by decide +kernel) (gx:=gap7Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw170 := cornerPower qLo qHi (6838071/8388608:ℚ) (7233102200592,7233102200611) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (9939145/8388608:ℚ) (13084193339004,13084193339030) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (546615/8388608:ℚ) (131892843615,131892843622) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw170,pw171,pw172,pw172]⟩

private def pw173 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw173.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_110101 : Fin 3 → ℚ := ![(840857/1048576:ℚ), (409947/1048576:ℚ), (-600479/4194304:ℚ)]

private def mixed_110101 : ℚ := (-303509/1048576:ℚ)

private def form_110101 : CornerBilinear := cornerBilinearOf 1 shift_110101 mixed_110101

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101) (cross:=mixed_110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101) (ps:=profiles) box_110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw174,pw92,pw110] (by decide +kernel) (gx:=gap7Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def pw175 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (20706493/33554432:ℚ) (4652894065544,4652894065571) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33819459/33554432:ℚ) (10125475880989,10125475880993) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (8123581/33554432:ℚ) (1055988851006,1055988851025) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (4459331/33554432:ℚ) (408142461137,408142461149) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw12,pw175,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (10707753/16777216:ℚ) (4907927676110,4907927676136) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (16555223/16777216:ℚ) (9791093829832,9791093829837) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2319145/16777216:ℚ) (434406102559,434406102572) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (3972311/16777216:ℚ) (1019356196789,1019356196808) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw48,pw175,![pw180,pw181,pw182,pw183]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw13.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011000 : Fin 3 → ℚ := ![(4608049/2097152:ℚ), (18520107/16777216:ℚ), (-1338165/1048576:ℚ)]

private def mixed_11011000 : ℚ := (-321991/131072:ℚ)

private def form_11011000 : CornerBilinear := cornerBilinearOf 1 shift_11011000 mixed_11011000

private theorem check_11011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011000) (cross:=mixed_11011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011000) (ps:=profiles) box_11011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt37 pt20 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw87,pw110,pw61] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11011001 : RayRectangle := box_1101100.half true true

private def pw184 := cornerPower qLo qHi (23881489/33554432:ℚ) (5833366741189,5833366741214) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (34838767/33554432:ℚ) (10613419015318,10613419015326) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (2909969/33554432:ℚ) (207486237484,207486237492) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (5478639/33554432:ℚ) (565603569915,565603569929) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw48,pw160,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw188.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw188 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_11011001 : Fin 3 → ℚ := ![(2945469/2097152:ℚ), (4269971/8388608:ℚ), (-680297/2097152:ℚ)]

private def mixed_11011001 : ℚ := (-155733/131072:ℚ)

private def form_11011001 : CornerBilinear := cornerBilinearOf 1 shift_11011001 mixed_11011001

private theorem check_11011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011001) (cross:=mixed_11011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011001) (ps:=profiles) box_11011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt35 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw189,pw69,pw69] (by decide +kernel) (gx:=gap11Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def box_110110100 : RayRectangle := box_11011010.half false false

private def pw190 := cornerPower qLo qHi (21456145/33554432:ℚ) (4922697412109,4922697412136) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33069807/33554432:ℚ) (9772053598244,9772053598249) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2581777/33554432:ℚ) (171640342633,171640342641) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (10001135/33554432:ℚ) (1468196752986,1468196753008) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw60,pw175,![pw190,pw191,pw192,pw193]⟩

private def shift_110110100 : Fin 3 → ℚ := ![(-818309/524288:ℚ), (5319411/8388608:ℚ), (-487263/1048576:ℚ)]

private def mixed_110110100 : ℚ := (528911/131072:ℚ)

private def form_110110100 : CornerBilinear := cornerBilinearOf 1 shift_110110100 mixed_110110100

private theorem check_110110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110100) (cross:=mixed_110110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110100) (ps:=profiles) box_110110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt38 pt24 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw50,pw127,pw92] (by decide +kernel) (gx:=gap14Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_110110101 : RayRectangle := box_11011010.half false true

private def box_1101101010 : RayRectangle := box_110110101.half false false

private def pw194 := cornerPower qLo qHi (1136563/2097152:ℚ) (3787409723870,3787409723898) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2009165/2097152:ℚ) (9343229675069,9343229675076) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (153523/2097152:ℚ) (158614939099,158614939106) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (895053/2097152:ℚ) (2593646200525,2593646200552) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw119,pw3,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (21484061/33554432:ℚ) (4932852620320,4932852620346) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (33041891/33554432:ℚ) (9758982288425,9758982288430) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1561117/33554432:ℚ) (77327073757,77327073763) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (11021795/33554432:ℚ) (1712673169753,1712673169776) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw119,pw175,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw203 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw203.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw203 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101101010 : Fin 3 → ℚ := ![(-252827/131072:ℚ), (1281603/2097152:ℚ), (-900365/2097152:ℚ)]

private def mixed_1101101010 : ℚ := (9423/2048:ℚ)

private def form_1101101010 : CornerBilinear := cornerBilinearOf 1 shift_1101101010 mixed_1101101010

private theorem check_1101101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101010) (cross:=mixed_1101101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101010) (ps:=profiles) box_1101101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw50,pw70,pw77] (by decide +kernel) (gx:=gap22Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1101101011 : RayRectangle := box_110110101.half false true

private def pw204 := cornerPower qLo qHi (10765047/16777216:ℚ) (4949615245535,4949615245561) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (16497929/16777216:ℚ) (9737442031890,9737442031895) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (279287/16777216:ℚ) (15166174776,15166174780) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (6012169/16777216:ℚ) (1966075078324,1966075078349) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw17,pw175,![pw204,pw205,pw206,pw207]⟩

private def gap23Cap : ℚ := 4*(pw202.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw202 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_1101101011 : Fin 3 → ℚ := ![(-538455/262144:ℚ), (5093611/8388608:ℚ), (-222717/524288:ℚ)]

private def mixed_1101101011 : ℚ := (311033/65536:ℚ)

private def form_1101101011 : CornerBilinear := cornerBilinearOf 1 shift_1101101011 mixed_1101101011

private theorem check_1101101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101011) (cross:=mixed_1101101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101011) (ps:=profiles) box_1101101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt25 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw50,pw208,pw72] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110101 :=
  adaptiveCornerCheck_split box_110110101 false check_1101101010 check_1101101011

private theorem check_11011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011010 :=
  adaptiveCornerCheck_split box_11011010 false check_110110100 check_110110101

private def box_11011011 : RayRectangle := box_1101101.half true true

private def box_110110110 : RayRectangle := box_11011011.half false false

private def pw209 := cornerPower qLo qHi (24503715/33554432:ℚ) (6076089387612,6076089387636) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (34216541/33554432:ℚ) (10314551019127,10314551019132) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1435043/33554432:ℚ) (67665710075,67665710081) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (6953565/33554432:ℚ) (825298339397,825298339414) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw60,pw160,![pw209,pw210,pw211,pw212]⟩

private def shift_110110110 : Fin 3 → ℚ := ![(122371/32768:ℚ), (13426217/16777216:ℚ), (-1532005/2097152:ℚ)]

private def mixed_110110110 : ℚ := (-581587/131072:ℚ)

private def form_110110110 : CornerBilinear := cornerBilinearOf 1 shift_110110110 mixed_110110110

private theorem check_110110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110110) (cross:=mixed_110110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110110) (ps:=profiles) box_110110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw86,pw127,pw14] (by decide +kernel) (gx:=gap14Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_110110111 : RayRectangle := box_11011011.half false true

private def box_1101101110 : RayRectangle := box_110110111.half true false

private def pw213 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (5818109/8388608:ℚ) (5599338262589,5599338262614) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (8337667/8388608:ℚ) (9903922021683,9903922021687) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (575229/8388608:ℚ) (143002218939,143002218946) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (2046211/8388608:ℚ) (1068638688558,1068638688577) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw60,pw213,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (11792147/16777216:ℚ) (5718727845118,5718727845143) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (16519405/16777216:ℚ) (9757540045289,9757540045294) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (257811/16777216:ℚ) (13359793784,13359793787) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (4985069/16777216:ℚ) (1460990996385,1460990996407) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw17,pw213,![pw218,pw219,pw220,pw221]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw188.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw188 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101101110 : Fin 3 → ℚ := ![(3353717/1048576:ℚ), (7894561/8388608:ℚ), (-125703/131072:ℚ)]

private def mixed_1101101110 : ℚ := (-237909/65536:ℚ)

private def form_1101101110 : CornerBilinear := cornerBilinearOf 1 shift_1101101110 mixed_1101101110

private theorem check_1101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101110) (cross:=mixed_1101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101110) (ps:=profiles) box_1101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw50,pw208,pw61] (by decide +kernel) (gx:=gap16Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1101101111 : RayRectangle := box_110110111.half true true

private def box_11011011110 : RayRectangle := box_1101101111.half false false

private def pw222 := cornerPower qLo qHi (11770555/16777216:ℚ) (5702140163120,5702140163144) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (16540997/16777216:ℚ) (9777762029675,9777762029680) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (760507/16777216:ℚ) (74202399035,74202399041) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4482373/16777216:ℚ) (1234470254101,1234470254122) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw119,pw213,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (12438287/16777216:ℚ) (6223280084767,6223280084790) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (16921841/16777216:ℚ) (10136972937582,10136972937586) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (379663/16777216:ℚ) (24673282389,24673282393) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (3814641/16777216:ℚ) (955976370224,955976370242) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw119,pw160,![pw226,pw227,pw228,pw229]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw131.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011011110 : Fin 3 → ℚ := ![(1401649/524288:ℚ), (8803571/16777216:ℚ), (-391073/1048576:ℚ)]

private def mixed_11011011110 : ℚ := (-104185/32768:ℚ)

private def form_11011011110 : CornerBilinear := cornerBilinearOf 1 shift_11011011110 mixed_11011011110

private theorem check_11011011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011011110) (cross:=mixed_11011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011011110) (ps:=profiles) box_11011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw87,pw208,pw110] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11011011111 : RayRectangle := box_1101101111.half false true

private def pw230 := cornerPower qLo qHi (12671997/16777216:ℚ) (6409629958839,6409629958861) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (16688131/16777216:ℚ) (9915971196104,9915971196108) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (89085/16777216:ℚ) (2479388249,2479388252) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (4105219/16777216:ℚ) (1073939892250,1073939892269) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw17,pw160,![pw230,pw231,pw232,pw233]⟩

private def shift_11011011111 : Fin 3 → ℚ := ![(1286925/131072:ℚ), (6274811/8388608:ℚ), (-177781/262144:ℚ)]

private def mixed_11011011111 : ℚ := (-106059/8192:ℚ)

private def form_11011011111 : CornerBilinear := cornerBilinearOf 1 shift_11011011111 mixed_11011011111

private theorem check_11011011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011011111) (cross:=mixed_11011011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011011111) (ps:=profiles) box_11011011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw87,pw120,pw14] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101111 :=
  adaptiveCornerCheck_split box_1101101111 false check_11011011110 check_11011011111

private theorem check_110110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110111 :=
  adaptiveCornerCheck_split box_110110111 true check_1101101110 check_1101101111

private theorem check_11011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011011 :=
  adaptiveCornerCheck_split box_11011011 false check_110110110 check_110110111

private theorem check_1101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw234 := cornerPower qLo qHi (29284173/33554432:ℚ) (8059384696689,8059384696704) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (37824691/33554432:ℚ) (12090895348962,12090895348981) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (75955/33554432:ℚ) (641900120,641900123) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw48,pw0,![pw234,pw235,pw236,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(3810903/2097152:ℚ), (5408765/8388608:ℚ), (-1059895/2097152:ℚ)]

private def mixed_1101110 : ℚ := (-455705/262144:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 1 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt39 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw237,pw141,pw141] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw238 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (26331581/33554432:ℚ) (6809987467780,6809987467800) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (36582979/33554432:ℚ) (11467858797358,11467858797372) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1165757/33554432:ℚ) (48675998515,48675998520) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (3028547/33554432:ℚ) (221045655826,221045655835) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw48,pw238,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (27293221/33554432:ℚ) (7208362693458,7208362693477) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (35621339/33554432:ℚ) (10993758168677,10993758168687) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (30245/33554432:ℚ) (149154563,149154566) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (4164059/33554432:ℚ) (366146300751,366146300762) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw60,pw238,![pw243,pw244,pw245,pw246]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw173.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111100 : Fin 3 → ℚ := ![(1231417/524288:ℚ), (10424795/16777216:ℚ), (-128971/262144:ℚ)]

private def mixed_110111100 : ℚ := (-169707/65536:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt51 pt44 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw189,pw208,pw121] (by decide +kernel) (gx:=gap14Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw247 := cornerPower qLo qHi (14196199/16777216:ℚ) (7673869863598,7673869863615) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (17261081/16777216:ℚ) (10460953386723,10460953386729) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (483865/16777216:ℚ) (36238030380,36238030384) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2581017/16777216:ℚ) (514680803518,514680803532) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw17,pw238,![pw247,pw248,pw249,pw250]⟩

private def shift_110111101 : Fin 3 → ℚ := ![(1761685/1048576:ℚ), (4861823/8388608:ℚ), (-237813/524288:ℚ)]

private def mixed_110111101 : ℚ := (-129449/65536:ℚ)

private def form_110111101 : CornerBilinear := cornerBilinearOf 1 shift_110111101 mixed_110111101

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111101) (cross:=mixed_110111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111101) (ps:=profiles) box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw86,pw120,pw69] (by decide +kernel) (gx:=gap16Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw251 := cornerPower qLo qHi (30938485/33554432:ℚ) (8792831026396,8792831026406) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (36170379/33554432:ℚ) (11263537216802,11263537216814) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (2615947/33554432:ℚ) (175254769787,175254769794) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw251,pw252,pw253,pw253]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111 : Fin 3 → ℚ := ![(-175575/131072:ℚ), (6207427/16777216:ℚ), (-448935/2097152:ℚ)]

private def mixed_11011111 : ℚ := (406505/262144:ℚ)

private def form_11011111 : CornerBilinear := cornerBilinearOf 1 shift_11011111 mixed_11011111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111) (cross:=mixed_11011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111) (ps:=profiles) box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw51,pw208,pw127] (by decide +kernel) (gx:=gap12Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def box_111000000 : RayRectangle := box_11100000.half false false

private def pw254 := cornerPower qLo qHi (19394593/33554432:ℚ) (4194393885531,4194393885558) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (30937055/33554432:ℚ) (8792186888512,8792186888523) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (520225/33554432:ℚ) (13549315664,13549315667) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (16256991/33554432:ℚ) (3171004696186,3171004696213) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw60,pw3,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (22601339/33554432:ℚ) (5345588398345,5345588398370) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (31924613/33554432:ℚ) (9241157543984,9241157543992) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (467333/33554432:ℚ) (11431782340,11431782344) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (13050245/33554432:ℚ) (2238501478137,2238501478162) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw60,pw175,![pw258,pw259,pw260,pw261]⟩

private def gap28Cap : ℚ := 4*(pw119.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw119 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111000000 : Fin 3 → ℚ := ![(1070961/1048576:ℚ), (5093611/8388608:ℚ), (-222717/524288:ℚ)]

private def mixed_111000000 : ℚ := (-109363/65536:ℚ)

private def form_111000000 : CornerBilinear := cornerBilinearOf 1 shift_111000000 mixed_111000000

private theorem check_111000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000000) (cross:=mixed_111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000000) (ps:=profiles) box_111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt43 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw50,pw120,pw13] (by decide +kernel) (gx:=gap28Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_111000001 : RayRectangle := box_11100000.half false true

private def pw262 := cornerPower qLo qHi (20210257/33554432:ℚ) (4477401481952,4477401481979) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (30121391/33554432:ℚ) (8427622851147,8427622851160) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (761263/33554432:ℚ) (24773114686,24773114690) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (17538479/33554432:ℚ) (3576219706183,3576219706210) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw48,pw3,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (11341333/16777216:ℚ) (5376107496292,5376107496317) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (15921643/16777216:ℚ) (9203872843851,9203872843860) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1241579/16777216:ℚ) (161365513768,161365513775) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (7533035/16777216:ℚ) (2810796680328,2810796680355) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw48,pw175,![pw266,pw267,pw268,pw269]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw120.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000001 : Fin 3 → ℚ := ![(-676109/262144:ℚ), (13962619/16777216:ℚ), (-1843931/2097152:ℚ)]

private def mixed_111000001 : ℚ := (734337/131072:ℚ)

private def form_111000001 : CornerBilinear := cornerBilinearOf 1 shift_111000001 mixed_111000001

private theorem check_111000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000001) (cross:=mixed_111000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000001) (ps:=profiles) box_111000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw126,pw208,pw85] (by decide +kernel) (gx:=gap29Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_split box_11100000 false check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def box_1110000100 : RayRectangle := box_111000010.half true false

private def pw270 := cornerPower qLo qHi (23992907/33554432:ℚ) (5876560804892,5876560804916) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (32630197/33554432:ℚ) (9566963003625,9566963003631) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (1172917/33554432:ℚ) (49150696794,49150696799) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (11658677/33554432:ℚ) (1872159006170,1872159006194) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw60,pw213,![pw270,pw271,pw272,pw273]⟩

private def shift_1110000100 : Fin 3 → ℚ := ![(-6648989/1048576:ℚ), (7894561/8388608:ℚ), (-125703/131072:ℚ)]

private def mixed_1110000100 : ℚ := (82829/8192:ℚ)

private def form_1110000100 : CornerBilinear := cornerBilinearOf 1 shift_1110000100 mixed_1110000100

private theorem check_1110000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000100) (cross:=mixed_1110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000100) (ps:=profiles) box_1110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt46 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw50,pw120,pw92] (by decide +kernel) (gx:=gap28Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1110000101 : RayRectangle := box_111000010.half true true

private def pw274 := cornerPower qLo qHi (25766559/33554432:ℚ) (6579837309418,6579837309439) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (32953697/33554432:ℚ) (9717729019753,9717729019758) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1496417/33554432:ℚ) (72309522862,72309522867) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (9885025/33554432:ℚ) (1441272479474,1441272479496) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw60,pw160,![pw274,pw275,pw276,pw277]⟩

private def shift_1110000101 : Fin 3 → ℚ := ![(793435/1048576:ℚ), (6274811/8388608:ℚ), (-177781/262144:ℚ)]

private def mixed_1110000101 : ℚ := (-109/512:ℚ)

private def form_1110000101 : CornerBilinear := cornerBilinearOf 1 shift_1110000101 mixed_1110000101

private theorem check_1110000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000101) (cross:=mixed_1110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000101) (ps:=profiles) box_1110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt49 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw50,pw120,pw61] (by decide +kernel) (gx:=gap28Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_111000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000010 :=
  adaptiveCornerCheck_split box_111000010 true check_1110000100 check_1110000101

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw278 := cornerPower qLo qHi (6506155/8388608:ℚ) (6684590839372,6684590839393) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (8173909/8388608:ℚ) (9597390389370,9597390389376) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (833877/8388608:ℚ) (257594014181,257594014190) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2931029/8388608:ℚ) (1888841498654,1888841498678) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw48,pw160,![pw278,pw279,pw280,pw281]⟩

private def shift_111000011 : Fin 3 → ℚ := ![(1850919/1048576:ℚ), (4599817/8388608:ℚ), (-445667/1048576:ℚ)]

private def mixed_111000011 : ℚ := (-88367/65536:ℚ)

private def form_111000011 : CornerBilinear := cornerBilinearOf 1 shift_111000011 mixed_111000011

private theorem check_111000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000011) (cross:=mixed_111000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000011) (ps:=profiles) box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt60 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw50,pw70,pw72] (by decide +kernel) (gx:=gap29Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw282 := cornerPower qLo qHi (26071677/33554432:ℚ) (6703758240066,6703758240087) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (32648579/33554432:ℚ) (9575506540497,9575506540503) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (7482755/33554432:ℚ) (927039796228,927039796246) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (15871363/33554432:ℚ) (3052615888023,3052615888050) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw12,pw160,![pw282,pw283,pw284,pw285]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(-13905/16384:ℚ), (12072677/16777216:ℚ), (-45261/65536:ℚ)]

private def mixed_1110001 : ℚ := (1276645/524288:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt61 pt28 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw50,pw69,pw188] (by decide +kernel) (gx:=gap8Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def box_1110010000 : RayRectangle := box_111001000.half false false

private def pw286 := cornerPower qLo qHi (25720793/33554432:ℚ) (6561323535788,6561323535810) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (32999463/33554432:ℚ) (9739128288238,9739128288243) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (493607/33554432:ℚ) (12467073231,12467073235) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (8882215/33554432:ℚ) (1216506120834,1216506120854) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw119,pw160,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (28757485/33554432:ℚ) (7830853762413,7830853762429) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (34157075/33554432:ℚ) (10286153455849,10286153455854) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1651219/33554432:ℚ) (84519298198,84519298204) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5845523/33554432:ℚ) (626801357296,626801357311) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw119,pw238,![pw290,pw291,pw292,pw293]⟩

private def gap30Cap : ℚ := 4*(pw202.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw202 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010000 : Fin 3 → ℚ := ![(77217/524288:ℚ), (4861823/8388608:ℚ), (-237813/524288:ℚ)]

private def mixed_1110010000 : ℚ := (183/1024:ℚ)

private def form_1110010000 : CornerBilinear := cornerBilinearOf 1 shift_1110010000 mixed_1110010000

private theorem check_1110010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010000) (cross:=mixed_1110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010000) (ps:=profiles) box_1110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw87,pw120,pw110] (by decide +kernel) (gx:=gap30Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1110010001 : RayRectangle := box_111001000.half false true

private def pw294 := cornerPower qLo qHi (29082103/33554432:ℚ) (7971419367808,7971419367824) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (33832457/33554432:ℚ) (10131644573543,10131644573547) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (2375177/33554432:ℚ) (150386092416,150386092423) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (6569481/33554432:ℚ) (754222894079,754222894095) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw60,pw238,![pw294,pw295,pw296,pw297]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw203.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw203 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010001 : Fin 3 → ℚ := ![(1075817/262144:ℚ), (7649229/16777216:ℚ), (-41293/131072:ℚ)]

private def mixed_1110010001 : ℚ := (-69713/16384:ℚ)

private def form_1110010001 : CornerBilinear := cornerBilinearOf 1 shift_1110010001 mixed_1110010001

private theorem check_1110010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010001) (cross:=mixed_1110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010001) (ps:=profiles) box_1110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt60 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw87,pw208,pw14] (by decide +kernel) (gx:=gap31Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_111001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001000 :=
  adaptiveCornerCheck_split box_111001000 false check_1110010000 check_1110010001

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw298 := cornerPower qLo qHi (29655893/33554432:ℚ) (8222130733192,8222130733206) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (33258667/33554432:ℚ) (9860654349145,9860654349149) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3898539/33554432:ℚ) (329838208334,329838208345) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (8092843/33554432:ℚ) (1049662908102,1049662908121) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw48,pw238,![pw298,pw299,pw300,pw301]⟩

private def shift_111001001 : Fin 3 → ℚ := ![(2684889/1048576:ℚ), (1158451/2097152:ℚ), (-902663/2097152:ℚ)]

private def mixed_111001001 : ℚ := (-315729/131072:ℚ)

private def form_111001001 : CornerBilinear := cornerBilinearOf 1 shift_111001001 mixed_111001001

private theorem check_111001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001001) (cross:=mixed_111001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001001) (ps:=profiles) box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt65 pt61 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw87,pw70,pw61] (by decide +kernel) (gx:=gap29Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def pw302 := cornerPower qLo qHi (31520275/33554432:ℚ) (9056337250063,9056337250072) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (35588589/33554432:ℚ) (10977742339786,10977742339796) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (4131309/33554432:ℚ) (361592575720,361592575731) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw60,pw0,![pw302,pw303,pw304,pw304]⟩

private def shift_111001010 : Fin 3 → ℚ := ![(-198267/524288:ℚ), (6207427/16777216:ℚ), (-448935/2097152:ℚ)]

private def mixed_111001010 : ℚ := (107915/131072:ℚ)

private def form_111001010 : CornerBilinear := cornerBilinearOf 1 shift_111001010 mixed_111001010

private theorem check_111001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001010) (cross:=mixed_111001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001010) (ps:=profiles) box_111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw189,pw70,pw121] (by decide +kernel) (gx:=gap28Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_111001011 : RayRectangle := box_11100101.half false true

private def pw305 := cornerPower qLo qHi (32038011/33554432:ℚ) (9293238129325,9293238129332) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (35070853/33554432:ℚ) (10725699702158,10725699702166) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (5710725/33554432:ℚ) (604047217043,604047217058) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw48,pw0,![pw305,pw306,pw307,pw307]⟩

private def shift_111001011 : Fin 3 → ℚ := ![(10301/131072:ℚ), (5728485/16777216:ℚ), (-198537/1048576:ℚ)]

private def mixed_111001011 : ℚ := (28027/65536:ℚ)

private def form_111001011 : CornerBilinear := cornerBilinearOf 1 shift_111001011 mixed_111001011

private theorem check_111001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001011) (cross:=mixed_111001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001011) (ps:=profiles) box_111001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw86,pw141,pw69] (by decide +kernel) (gx:=gap29Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw308 := cornerPower qLo qHi (29805913/33554432:ℚ) (8288151896340,8288151896354) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (33108647/33554432:ℚ) (9790250670920,9790250670924) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (7942823/33554432:ℚ) (1018990371168,1018990371187) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (12137127/33554432:ℚ) (1995384886434,1995384886459) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw12,pw238,![pw308,pw309,pw310,pw311]⟩

private def shift_11100110 : Fin 3 → ℚ := ![(2667873/2097152:ℚ), (11969513/16777216:ℚ), (-715579/1048576:ℚ)]

private def mixed_11100110 : ℚ := (-102963/262144:ℚ)

private def form_11100110 : CornerBilinear := cornerBilinearOf 1 shift_11100110 mixed_11100110

private theorem check_11100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100110) (cross:=mixed_11100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100110) (ps:=profiles) box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt66 pt62 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw50,pw69,pw13] (by decide +kernel) (gx:=gap8Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def box_111001110 : RayRectangle := box_11100111.half true false

private def pw312 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (30853531/33554432:ℚ) (8754594058860,8754594058871) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (34158181/33554432:ℚ) (10286681354506,10286681354511) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (4798053/33554432:ℚ) (458359446985,458359446998) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (6895205/33554432:ℚ) (814346953279,814346953296) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw48,pw312,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower qLo qHi (247617/262144:ℚ) (9136022857576,9136022857584) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (260287/262144:ℚ) (9887955811193,9887955811196) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (63679/262144:ℚ) (1061625399910,1061625399929) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (80063/262144:ℚ) (1526065017125,1526065017147) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw12,pw312,![pw317,pw318,pw319,pw320]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw27.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111001110 : Fin 3 → ℚ := ![(5813541/1048576:ℚ), (-5641675/16777216:ℚ), (542363/1048576:ℚ)]

private def mixed_111001110 : ℚ := (-691425/131072:ℚ)

private def form_111001110 : CornerBilinear := cornerBilinearOf 1 shift_111001110 mixed_111001110

private theorem check_111001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001110) (cross:=mixed_111001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001110) (ps:=profiles) box_111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw87,pw69,pw61] (by decide +kernel) (gx:=gap8Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_111001111 : RayRectangle := box_11100111.half true true

private def pw321 := cornerPower qLo qHi (8237929/8388608:ℚ) (9716803135983,9716803135988) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8539287/8388608:ℚ) (10286188298762,10286188298767) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2247831/8388608:ℚ) (1240276029087,1240276029108) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw321,pw322,pw323,pw323]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111001111 : Fin 3 → ℚ := ![(2339607/2097152:ℚ), (1724215/8388608:ℚ), (-15911/262144:ℚ)]

private def mixed_111001111 : ℚ := (-18065/32768:ℚ)

private def form_111001111 : CornerBilinear := cornerBilinearOf 1 shift_111001111 mixed_111001111

private theorem check_111001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001111) (cross:=mixed_111001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001111) (ps:=profiles) box_111001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt68 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw86,pw110,pw14] (by decide +kernel) (gx:=gap8Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100111 :=
  adaptiveCornerCheck_split box_11100111 true check_111001110 check_111001111

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw324 := cornerPower qLo qHi (13858297/16777216:ℚ) (7386389634071,7386389634089) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (15501831/16777216:ℚ) (8822208231588,8822208231599) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (7113223/16777216:ℚ) (2566600185574,2566600185601) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (11307527/16777216:ℚ) (5350730648701,5350730648726) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw3,pw160,![pw324,pw325,pw326,pw327]⟩

private def shift_111010 : Fin 3 → ℚ := ![(944185/2097152:ℚ), (6624627/16777216:ℚ), (-563753/4194304:ℚ)]

private def mixed_111010 : ℚ := (220339/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 1 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt62 pt30 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw50,pw77,pw153] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw328 := cornerPower qLo qHi (3364007/4194304:ℚ) (7049459433456,7049459433476) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (3976025/4194304:ℚ) (9187804704813,9187804704822) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1354585/4194304:ℚ) (1667306269908,1667306269931) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (2403161/4194304:ℚ) (4136508929773,4136508929800) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw101,pw160,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (14901217/16777216:ℚ) (8286618643190,8286618643203) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (16556063/16777216:ℚ) (9791881239785,9791881239789) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (6070303/16777216:ℚ) (1996291496652,1996291496676) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (8167455/16777216:ℚ) (3195127460193,3195127460221) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw101,pw238,![pw332,pw333,pw334,pw335]⟩

private def shift_11101100 : Fin 3 → ℚ := ![(-3806375/2097152:ℚ), (24918009/16777216:ℚ), (-25975/16384:ℚ)]

private def mixed_11101100 : ℚ := (421929/131072:ℚ)

private def form_11101100 : CornerBilinear := cornerBilinearOf 1 shift_11101100 mixed_11101100

private theorem check_11101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101100) (cross:=mixed_11101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101100) (ps:=profiles) box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt69 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw50,pw61,pw35] (by decide +kernel) (gx:=gap13Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw336 := cornerPower qLo qHi (3769363/4194304:ℚ) (8442489176981,8442489176994) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (4094957/4194304:ℚ) (9627192471861,9627192471866) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (1997805/4194304:ℚ) (3086546233676,3086546233704) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (2522093/4194304:ℚ) (4465639628354,4465639628381) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw238,![pw336,pw337,pw338,pw339]⟩

private def shift_11101101 : Fin 3 → ℚ := ![(-709897/1048576:ℚ), (8879133/8388608:ℚ), (-1074715/1048576:ℚ)]

private def mixed_11101101 : ℚ := (113017/65536:ℚ)

private def form_11101101 : CornerBilinear := cornerBilinearOf 1 shift_11101101 mixed_11101101

private theorem check_11101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101101) (cross:=mixed_11101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101101) (ps:=profiles) box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt75 pt73 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw50,pw13,pw131] (by decide +kernel) (gx:=gap15Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw340 := cornerPower qLo qHi (33580807/33554432:ℚ) (10012461243731,10012461243734) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (33528057/33554432:ℚ) (9987544484651,9987544484654) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (12556537/33554432:ℚ) (2105771242456,2105771242481) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw101,pw0,![pw340,pw341,pw342,pw342]⟩

private def shift_11101110 : Fin 3 → ℚ := ![(6528621/2097152:ℚ), (64493/8388608:ℚ), (216489/2097152:ℚ)]

private def mixed_11101110 : ℚ := (-316285/131072:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw87,pw61,pw13] (by decide +kernel) (gx:=gap13Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw343 := cornerPower qLo qHi (33576725/33554432:ℚ) (10010532270193,10010532270196) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (33532139/33554432:ℚ) (9989471822263,9989471822266) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (16754923/33554432:ℚ) (3326315912703,3326315912730) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw343,pw344,pw345,pw345]⟩

private def shift_11101111 : Fin 3 → ℚ := ![(-375591/1048576:ℚ), (21968395/16777216:ℚ), (-2750877/2097152:ℚ)]

private def mixed_11101111 : ℚ := (44569/32768:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw50,pw13,pw188] (by decide +kernel) (gx:=gap15Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw346 := cornerPower qLo qHi (30575439/33554432:ℚ) (8629858354722,8629858354733) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (28144817/33554432:ℚ) (7568081411142,7568081411159) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (36533425/33554432:ℚ) (11443247820618,11443247820632) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw160,![pw346,pw347,pw347,pw348]⟩

private def pw349 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(314221/524288:ℚ), (5373831/16777216:ℚ), (-72621/1048576:ℚ)]

private def mixed_11110 : ℚ := (167409/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt73 pt31 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw29,pw132,pw349] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw350 := cornerPower qLo qHi (14578713/16777216:ℚ) (8004167399244,8004167399259) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (14781415/16777216:ℚ) (8181273359657,8181273359671) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (10587111/16777216:ℚ) (4820573921208,4820573921235) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw350,pw351,pw352,pw351]⟩

private def pw353 := cornerPower qLo qHi (15644139/16777216:ℚ) (8950916266290,8950916266300) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (15813141/16777216:ℚ) (9104659028769,9104659028778) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (11618837/16777216:ℚ) (5586087868598,5586087868623) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (13715989/16777216:ℚ) (7266532896019,7266532896037) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw160,pw238,![pw353,pw354,pw355,pw356]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(227181/1048576:ℚ), (5130821/8388608:ℚ), (-478037/1048576:ℚ)]

private def mixed_1111100 : ℚ := (153729/262144:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 1 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt76 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw50,pw34,pw78] (by decide +kernel) (gx:=gap18Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw357 := cornerPower qLo qHi (8160327/8388608:ℚ) (9572126808065,9572126808071) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (7568313/8388608:ℚ) (8495065528349,8495065528361) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (8616889/8388608:ℚ) (10434739487484,10434739487490) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw238,![pw357,pw358,pw358,pw359]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(2386393/4194304:ℚ), (5828635/16777216:ℚ), (-228649/2097152:ℚ)]

private def mixed_1111101 : ℚ := (64983/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 1 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt81 pt79 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw126,pw78,pw189] (by decide +kernel) (gx:=gap19Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw360 := cornerPower qLo qHi (31687405/33554432:ℚ) (9132564191423,9132564191432) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (33324307/33554432:ℚ) (9891517411420,9891517411423) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (16547091/33554432:ℚ) (3261157386638,3261157386666) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (18644243/33554432:ℚ) (3940119810608,3940119810636) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw3,pw312,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (32494503/33554432:ℚ) (9503982637852,9503982637858) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (32517209/33554432:ℚ) (9514510594839,9514510594845) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (24128601/33554432:ℚ) (5929324747111,5929324747134) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (26225753/33554432:ℚ) (6766658548175,6766658548195) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw160,pw312,![pw364,pw365,pw366,pw367]⟩

private def shift_11111100 : Fin 3 → ℚ := ![(-753467/2097152:ℚ), (9739901/8388608:ℚ), (-1136477/1048576:ℚ)]

private def mixed_11111100 : ℚ := (81569/65536:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 1 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt83 pt81 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw50,pw173,pw132] (by decide +kernel) (gx:=gap18Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw368 := cornerPower qLo qHi (15939189/16777216:ℚ) (9219954093091,9219954093099) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (16566667/16777216:ℚ) (9801823362515,9801823362519) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (10275211/16777216:ℚ) (4597431705046,4597431705073) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (11323787/16777216:ℚ) (5362930866132,5362930866158) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw175,pw312,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (8392999/8388608:ℚ) (10008297724442,10008297724445) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (8384217/8388608:ℚ) (9991704815908,9991704815911) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (5238489/8388608:ℚ) (4741336113895,4741336113921) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw175,pw0,![pw372,pw373,pw374,pw374]⟩

private def shift_111111010 : Fin 3 → ℚ := ![(-1029351/2097152:ℚ), (25935623/16777216:ℚ), (-3171/2048:ℚ)]

private def mixed_111111010 : ℚ := (97851/65536:ℚ)

private def form_111111010 : CornerBilinear := cornerBilinearOf 1 shift_111111010 mixed_111111010

private theorem check_111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111010) (cross:=mixed_111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111010) (ps:=profiles) box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt78 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw50,pw188,pw131] (by decide +kernel) (gx:=gap20Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw375 := cornerPower qLo qHi (8391669/8388608:ℚ) (10005784139606,10005784139609) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (8385547/8388608:ℚ) (9994217094899,9994217094902) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (6288395/8388608:ℚ) (6333471284710,6333471284732) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw160,pw0,![pw375,pw376,pw377,pw377]⟩

private def shift_111111011 : Fin 3 → ℚ := ![(-980081/262144:ℚ), (14998027/4194304:ℚ), (-3752267/1048576:ℚ)]

private def mixed_111111011 : ℚ := (621445/131072:ℚ)

private def form_111111011 : CornerBilinear := cornerBilinearOf 1 shift_111111011 mixed_111111011

private theorem check_111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111011) (cross:=mixed_111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111011) (ps:=profiles) box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt84 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw50,pw173,pw153] (by decide +kernel) (gx:=gap21Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw378 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw378,pw379,pw379,pw379]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(164117/524288:ℚ), (2520457/4194304:ℚ), (-104531/262144:ℚ)]

private def mixed_1111111 : ℚ := (109167/262144:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 1 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt87 pt82 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw50,pw126,pw87] (by decide +kernel) (gx:=gap19Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)], ![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)], ![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)], ![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)], ![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)], ![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)], ![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)], ![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip111101Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip100101Chart2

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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1150787/33554432:ℚ) (47689013685,47689013689) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (65958077/33554432:ℚ) (29188728158981,29188728159195) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (10920147/16777216:ℚ) (5063118667372,5063118667398) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (5857069/16777216:ℚ) (1886294259223,1886294259247) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (22634285/16777216:ℚ) (16073832360013,16073832360068) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(25975481/33554432:ℚ), (-24565/524288:ℚ), (-2547205/33554432:ℚ)]

private def mixed_0 : ℚ := (-3126211/16777216:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw17 := cornerPower qLo qHi (5531333/8388608:ℚ) (5168250209391,5168250209417) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (7051579/8388608:ℚ) (7594308603166,7594308603183) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (9725637/8388608:ℚ) (12641517732154,12641517732177) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (9184715/16777216:ℚ) (3848468065569,3848468065597) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7592501/16777216:ℚ) (2846045748662,2846045748689) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw20]⟩

private def pw22 := cornerPower qLo qHi (26342099/33554432:ℚ) (6814299403398,6814299403419) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (23989549/33554432:ℚ) (5875257271178,5875257271202) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (7212333/33554432:ℚ) (874503506107,874503506124) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9564883/33554432:ℚ) (1367993789722,1367993789743) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(12669129/16777216:ℚ), (415939/8388608:ℚ), (-796107/8388608:ℚ)]

private def mixed_100 : ℚ := (-13585/1048576:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw31 := cornerPower qLo qHi (5602049/8388608:ℚ) (5273366122754,5273366122779) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4883711/8388608:ℚ) (4242569823043,4242569823071) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2786559/8388608:ℚ) (1743422397201,1743422397224) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (3504897/8388608:ℚ) (2507702468402,2507702468429) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (6570781/8388608:ℚ) (6790135159363,6790135159384) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3914979/8388608:ℚ) (2988409279106,2988409279133) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (10206435/8388608:ℚ) (13646262501142,13646262501174) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw35,pw36,pw37,pw36]⟩

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(831647/1048576:ℚ), (77769/2097152:ℚ), (-796107/8388608:ℚ)]

private def mixed_1010 : ℚ := (-12627/131072:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw14,pw39,pw40] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw41 := cornerPower qLo qHi (24803749/33554432:ℚ) (6194429401766,6194429401789) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (17139291/33554432:ℚ) (3448069680829,3448069680857) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (25527899/33554432:ℚ) (6483503727500,6483503727521) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (362075/33554432:ℚ) (7628793614,7628793618) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (29026381/33554432:ℚ) (7947225125557,7947225125573) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (21305267/33554432:ℚ) (4867945240743,4867945240769) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (4528051/33554432:ℚ) (418156128353,418156128365) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw45,pw46,pw46,pw47]⟩

private def pw48 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw48.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(785223/1048576:ℚ), (260401/4194304:ℚ), (-1697077/16777216:ℚ)]

private def mixed_10110 : ℚ := (-288729/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw50,pw51,pw52] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw53 := cornerPower qLo qHi (30152751/33554432:ℚ) (8441533818168,8441533818181) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (20178897/33554432:ℚ) (4466394910406,4466394910433) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (36956113/33554432:ℚ) (11653801410958,11653801410973) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw53,pw54,pw55,pw54]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw56.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(1639057/2097152:ℚ), (-381333/4194304:ℚ), (-1971521/16777216:ℚ)]

private def mixed_10111 : ℚ := (353005/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw13,pw58,pw59] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw60 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw60,pw61,pw60,pw60]⟩

private def pw62 := cornerPower qLo qHi (11618391/16777216:ℚ) (5585748013274,5585748013299) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (13547433/16777216:ℚ) (7125507655488,7125507655508) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3229783/16777216:ℚ) (734320323411,734320323427) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw62,pw63,pw64,pw62]⟩

private def pw65 := cornerPower qLo qHi (15655539/16777216:ℚ) (8961256544282,8961256544292) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (17898893/16777216:ℚ) (11080194737883,11080194737894) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (7266931/16777216:ℚ) (2655057824110,2655057824136) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw65,pw66,pw67,pw67]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw56.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(7356131/8388608:ℚ), (235339/8388608:ℚ), (582253/16777216:ℚ)]

private def mixed_1100 : ℚ := (-78973/4194304:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw69,pw57,pw70] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw71 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (27248347/33554432:ℚ) (7189587402683,7189587402702) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (31471909/33554432:ℚ) (9034321841088,9034321841098) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (10471131/33554432:ℚ) (1579047636935,1579047636958) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (18859739/33554432:ℚ) (4012544433629,4012544433657) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw71,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (30138257/33554432:ℚ) (8435103379427,8435103379440) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (28581999/33554432:ℚ) (7755250036353,7755250036369) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3416175/33554432:ℚ) (267537524050,267537524060) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (4972433/33554432:ℚ) (485041932388,485041932401) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw71,![pw76,pw77,pw78,pw79]⟩

private def gap8Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw56.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(4852477/8388608:ℚ), (199073/2097152:ℚ), (-1972567/16777216:ℚ)]

private def mixed_11010 : ℚ := (215407/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw80,pw81,pw50] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw82 := cornerPower qLo qHi (14017543/16777216:ℚ) (7521368180147,7521368180164) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15342585/16777216:ℚ) (8678998303303,8678998303315) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1434631/16777216:ℚ) (202904765807,202904765815) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (5628935/16777216:ℚ) (1771178496949,1771178496972) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw26,pw71,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (16049529/16777216:ℚ) (9321320045781,9321320045789) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (17504903/16777216:ℚ) (10696123568041,10696123568049) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3466617/16777216:ℚ) (821477053934,821477053951) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw86,pw87,pw88,pw88]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw48.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw89.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(426411/524288:ℚ), (129091/4194304:ℚ), (75515/8388608:ℚ)]

private def mixed_110110 : ℚ := (-1241/1048576:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 2 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw90,pw52,pw40] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw91 := cornerPower qLo qHi (14391357/16777216:ℚ) (7841745286340,7841745286355) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (14968771/16777216:ℚ) (8346239853239,8346239853252) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (288707/16777216:ℚ) (15984901558,15984901562) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (3905597/16777216:ℚ) (992355491514,992355491532) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw38,pw71,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (32618597/33554432:ℚ) (9561573035233,9561573035239) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (34490267/33554432:ℚ) (10445639074701,10445639074707) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3258469/33554432:ℚ) (248228100846,248228100856) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw95,pw96,pw97,pw97]⟩

private def pw98 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw99.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(665257/2097152:ℚ), (293255/2097152:ℚ), (-120609/1048576:ℚ)]

private def mixed_1101110 : ℚ := (228089/524288:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 2 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw101,pw102,pw103] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def pw104 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (15293267/16777216:ℚ) (8634822258481,8634822258492) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16164013/16777216:ℚ) (9426924723825,9426924723832) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (613203/16777216:ℚ) (52750383958,52750383963) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (2710355/16777216:ℚ) (556154102556,556154102570) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw38,pw104,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (7986987/8388608:ℚ) (9251865839715,9251865839723) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (7741653/8388608:ℚ) (8805504262877,8805504262888) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (401621/8388608:ℚ) (80918908725,80918908731) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (646955/8388608:ℚ) (172277533215,172277533222) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw104,![pw109,pw110,pw111,pw112]⟩

private def gap13Cap : ℚ := 4*(pw98.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw98 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw89.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011110 : Fin 3 → ℚ := ![(776835/2097152:ℚ), (287461/2097152:ℚ), (-2502895/16777216:ℚ)]

private def mixed_11011110 : ℚ := (-5871/262144:ℚ)

private def form_11011110 : CornerBilinear := cornerBilinearOf 2 shift_11011110 mixed_11011110

private theorem check_11011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110) (cross:=mixed_11011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110) (ps:=profiles) box_11011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt16 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw80,pw99,pw48] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw113 := cornerPower qLo qHi (31085165/33554432:ℚ) (8858994909327,8858994909337) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (31829395/33554432:ℚ) (9197510021218,9197510021226) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (372115/33554432:ℚ) (7966784337,7966784340) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (3822189/33554432:ℚ) (319658730925,319658730936) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw98,pw104,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (32959455/33554432:ℚ) (9720420390242,9720420390247) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (34149409/33554432:ℚ) (10282494715228,10282494715233) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1502175/33554432:ℚ) (72751013752,72751013757) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw98,pw0,![pw117,pw118,pw119,pw119]⟩

private def pw120 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw121.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw49.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_110111110 : Fin 3 → ℚ := ![(-277233/524288:ℚ), (380635/2097152:ℚ), (-2790961/16777216:ℚ)]

private def mixed_110111110 : ℚ := (157773/131072:ℚ)

private def form_110111110 : CornerBilinear := cornerBilinearOf 2 shift_110111110 mixed_110111110

private theorem check_110111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111110) (cross:=mixed_110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111110) (ps:=profiles) box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw122,pw99,pw123] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def pw124 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (31949325/33554432:ℚ) (9252497880005,9252497880013) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (33062387/33554432:ℚ) (9768578648129,9768578648134) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (492045/33554432:ℚ) (12404601880,12404601883) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2589197/33554432:ℚ) (172422849769,172422849777) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw98,pw124,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw124,![pw129,pw129,pw120,pw120]⟩

private def gap17Cap : ℚ := 4*(pw120.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw49.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101111110 : Fin 3 → ℚ := ![(-4101735/1048576:ℚ), (122667/262144:ℚ), (-1840005/4194304:ℚ)]

private def mixed_1101111110 : ℚ := (76563/16384:ℚ)

private def form_1101111110 : CornerBilinear := cornerBilinearOf 2 shift_1101111110 mixed_1101111110

private theorem check_1101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111110) (cross:=mixed_1101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111110) (ps:=profiles) box_1101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw100,pw121,pw99] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw0,pw0,pw3,pw3]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw68.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_1101111111 : Fin 3 → ℚ := ![(1068735/1048576:ℚ), (0:ℚ), (0:ℚ)]

private def mixed_1101111111 : ℚ := (-19223/32768:ℚ)

private def form_1101111111 : CornerBilinear := cornerBilinearOf 2 shift_1101111111 mixed_1101111111

private theorem check_1101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111111) (cross:=mixed_1101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111111) (ps:=profiles) box_1101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw122,pw121,pw130] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111111 :=
  adaptiveCornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw131 := cornerPower qLo qHi (27924633/33554432:ℚ) (7474455477374,7474455477392) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (22407015/33554432:ℚ) (5272925625480,5272925625506) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (14018407/33554432:ℚ) (2507367657998,2507367658024) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2758809/33554432:ℚ) (190664965701,190664965709) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (996677/1048576:ℚ) (9226962289907,9226962289915) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (838331/1048576:ℚ) (7014010155336,7014010155356) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (314043/1048576:ℚ) (1479437162288,1479437162310) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (51899/1048576:ℚ) (85295297727,85295297733) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw26,pw71,![pw135,pw136,pw137,pw138]⟩

private def shift_111000 : Fin 3 → ℚ := ![(739379/1048576:ℚ), (199073/2097152:ℚ), (-1972567/16777216:ℚ)]

private def mixed_111000 : ℚ := (-172873/1048576:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw49,pw52,pw81] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw139 := cornerPower qLo qHi (32133457/33554432:ℚ) (9337157523762,9337157523770) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (26586799/33554432:ℚ) (6914900020247,6914900020267) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (18198191/33554432:ℚ) (3791762377430,3791762377458) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (9809583/33554432:ℚ) (1423877298091,1423877298112) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw12,pw71,![pw139,pw140,pw141,pw142]⟩

private def shift_111001 : Fin 3 → ℚ := ![(684323/2097152:ℚ), (-318341/2097152:ℚ), (-383697/16777216:ℚ)]

private def mixed_111001 : ℚ := (861955/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 2 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt10 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw27,pw13,pw81] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def pw143 := cornerPower qLo qHi (3826799/4194304:ℚ) (8647290572257,8647290572268) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3513233/4194304:ℚ) (7551486635060,7551486635078) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (629649/4194304:ℚ) (495092201005,495092201018) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (418927/4194304:ℚ) (259543918686,259543918696) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw98,pw71,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (32655857/33554432:ℚ) (9578889967650,9578889967656) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (30258703/33554432:ℚ) (8488595610917,8488595610929) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2995727/33554432:ℚ) (217261017028,217261017036) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1198577/33554432:ℚ) (50865837634,50865837638) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw98,pw104,![pw147,pw148,pw149,pw150]⟩

private def gap20Cap : ℚ := 4*(pw120.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_111010000 : Fin 3 → ℚ := ![(1963085/1048576:ℚ), (287461/2097152:ℚ), (-2502895/16777216:ℚ)]

private def mixed_111010000 : ℚ := (-115887/65536:ℚ)

private def form_111010000 : CornerBilinear := cornerBilinearOf 2 shift_111010000 mixed_111010000

private theorem check_111010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010000) (cross:=mixed_111010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010000) (ps:=profiles) box_111010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt22 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw68,pw151,pw151] (by decide +kernel) (gx:=gap20Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw152 := cornerPower qLo qHi (1951305/2097152:ℚ) (8920375632482,8920375632492) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1718711/2097152:ℚ) (7294849944704,7294849944722) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (407991/2097152:ℚ) (746662653762,746662653778) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (116297/2097152:ℚ) (102138573231,102138573237) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw38,pw71,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (8178163/8388608:ℚ) (9605308215069,9605308215075) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (7550477/8388608:ℚ) (8463356381904,8463356381916) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1259021/8388608:ℚ) (494919605934,494919605947) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (210445/8388608:ℚ) (29052681776,29052681780) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw38,pw104,![pw156,pw157,pw158,pw159]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw121.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010001 : Fin 3 → ℚ := ![(-1428035/524288:ℚ), (-247003/1048576:ℚ), (579065/4194304:ℚ)]

private def mixed_111010001 : ℚ := (549693/131072:ℚ)

private def form_111010001 : CornerBilinear := cornerBilinearOf 2 shift_111010001 mixed_111010001

private theorem check_111010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010001) (cross:=mixed_111010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010001) (ps:=profiles) box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw57,pw102,pw99] (by decide +kernel) (gx:=gap21Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def box_1110100100 : RayRectangle := box_111010010.half true false

private def pw160 := cornerPower qLo qHi (4139867/4194304:ℚ) (9795073301634,9795073301638) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (3986597/4194304:ℚ) (9226555113364,9226555113372) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (316581/4194304:ℚ) (166492476693,166492476700) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (54437/4194304:ℚ) (10222263796,10222263800) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw98,pw124,![pw160,pw161,pw162,pw163]⟩

private def shift_1110100100 : Fin 3 → ℚ := ![(-986939/1048576:ℚ), (122667/262144:ℚ), (-1840005/4194304:ℚ)]

private def mixed_1110100100 : ℚ := (94829/65536:ℚ)

private def form_1110100100 : CornerBilinear := cornerBilinearOf 2 shift_1110100100 mixed_1110100100

private theorem check_1110100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100100) (cross:=mixed_1110100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100100) (ps:=profiles) box_1110100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw80,pw130,pw130] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1110100101 : RayRectangle := box_111010010.half true true

private def box_11101001010 : RayRectangle := box_1110100101.half false false

private def pw164 := cornerPower qLo qHi (33003537/33554432:ℚ) (9741034051327,9741034051332) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (32008175/33554432:ℚ) (9279524803793,9279524803801) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1599471/33554432:ℚ) (80359742099,80359742105) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (497681/33554432:ℚ) (12630554933,12630554937) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw120,pw124,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (16832699/16777216:ℚ) (10052466090866,10052466090869) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (16721733/16777216:ℚ) (9947635306650,9947635306654) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (468805/16777216:ℚ) (34466717218,34466717223) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw120,pw0,![pw168,pw169,pw170,pw170]⟩

private def pw171 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap22Cap : ℚ := 4*(pw171.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw171 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_11101001010 : Fin 3 → ℚ := ![(-2887059/262144:ℚ), (0:ℚ), (0:ℚ)]

private def mixed_11101001010 : ℚ := (386715/32768:ℚ)

private def form_11101001010 : CornerBilinear := cornerBilinearOf 2 shift_11101001010 mixed_11101001010

private theorem check_11101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001010) (cross:=mixed_11101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001010) (ps:=profiles) box_11101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw100,pw121,pw172] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11101001011 : RayRectangle := box_1110100101.half false true

private def pw173 := cornerPower qLo qHi (4209201/4194304:ℚ) (10056351904675,10056351904678) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (4179407/4194304:ℚ) (9943765052024,9943765052027) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (247247/4194304:ℚ) (112523398718,112523398724) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw98,pw0,![pw173,pw174,pw175,pw175]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw172.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101001011 : Fin 3 → ℚ := ![(-599473/262144:ℚ), (139763/524288:ℚ), (-1143793/4194304:ℚ)]

private def mixed_11101001011 : ℚ := (107189/32768:ℚ)

private def form_11101001011 : CornerBilinear := cornerBilinearOf 2 shift_11101001011 mixed_11101001011

private theorem check_11101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001011) (cross:=mixed_11101001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001011) (ps:=profiles) box_11101001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt35 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw100,pw130,pw121] (by decide +kernel) (gx:=gap23Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1110100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100101 :=
  adaptiveCornerCheck_split box_1110100101 false check_11101001010 check_11101001011

private theorem check_111010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_split box_111010010 true check_1110100100 check_1110100101

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw176 := cornerPower qLo qHi (33687011/33554432:ℚ) (10062696769475,10062696769479) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33421853/33554432:ℚ) (9937447973346,9937447973349) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (4061725/33554432:ℚ) (351987287059,351987287070) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw176,pw177,pw178,pw178]⟩

private def shift_111010011 : Fin 3 → ℚ := ![(688037/1048576:ℚ), (1036009/2097152:ℚ), (-8393845/16777216:ℚ)]

private def mixed_111010011 : ℚ := (339/1024:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 2 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt38 pt34 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw100,pw151,pw99] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw179 := cornerPower qLo qHi (32749533/33554432:ℚ) (9622477823620,9622477823626) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (30165027/33554432:ℚ) (8446981628803,8446981628815) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (9193507/33554432:ℚ) (1284769523665,1284769523686) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4999203/33554432:ℚ) (489187275796,489187275809) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw26,pw104,![pw179,pw180,pw181,pw182]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw99.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101010 : Fin 3 → ℚ := ![(-1195525/1048576:ℚ), (-30523/2097152:ℚ), (-502415/8388608:ℚ)]

private def mixed_11101010 : ℚ := (635903/262144:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 2 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt29 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw57,pw81,pw151] (by decide +kernel) (gx:=gap24Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw183 := cornerPower qLo qHi (16564949/16777216:ℚ) (9800212343349,9800212343353) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (15940907/16777216:ℚ) (9221529230261,9221529230269) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (2309419/16777216:ℚ) (431522151227,431522151239) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1260843/16777216:ℚ) (165351759203,165351759210) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw38,pw124,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (33243795/33554432:ℚ) (9853666678000,9853666678004) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (31767917/33554432:ℚ) (9169369306073,9169369306081) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (8699245/33554432:ℚ) (1177027697202,1177027697222) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (6602093/33554432:ℚ) (760165743819,760165743835) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw26,pw124,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_111010110 : Fin 3 → ℚ := ![(3138495/2097152:ℚ), (354173/524288:ℚ), (-11135335/16777216:ℚ)]

private def mixed_111010110 : ℚ := (-9627/16384:ℚ)

private def form_111010110 : CornerBilinear := cornerBilinearOf 2 shift_111010110 mixed_111010110

private theorem check_111010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010110) (cross:=mixed_111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010110) (ps:=profiles) box_111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw80,pw191,pw102] (by decide +kernel) (gx:=gap24Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def box_1110101110 : RayRectangle := box_111010111.half false false

private def pw192 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (33138423/33554432:ℚ) (9804209594621,9804209594625) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31873289/33554432:ℚ) (9217621367217,9217621367225) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (6707465/33554432:ℚ) (779484940353,779484940370) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (4610313/33554432:ℚ) (430260471359,430260471371) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw192,pw124,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (33826611/33554432:ℚ) (10128869961543,10128869961546) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (33282253/33554432:ℚ) (9871740077820,9871740077824) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (6019277/33554432:ℚ) (656586828433,656586828448) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw192,pw0,![pw197,pw198,pw199,pw199]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw99.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110101110 : Fin 3 → ℚ := ![(93943/32768:ℚ), (753613/1048576:ℚ), (-11911187/16777216:ℚ)]

private def mixed_1110101110 : ℚ := (-131075/65536:ℚ)

private def form_1110101110 : CornerBilinear := cornerBilinearOf 2 shift_1110101110 mixed_1110101110

private theorem check_1110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101110) (cross:=mixed_1110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101110) (ps:=profiles) box_1110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt39 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw100,pw102,pw123] (by decide +kernel) (gx:=gap25Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1110101111 : RayRectangle := box_111010111.half false true

private def pw200 := cornerPower qLo qHi (34155321/33554432:ℚ) (10285316284449,10285316284454) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (32953543/33554432:ℚ) (9717657041755,9717657041760) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (7787719/33554432:ℚ) (987632769575,987632769593) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw200,pw201,pw202,pw202]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw123.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110101111 : Fin 3 → ℚ := ![(2146637/524288:ℚ), (515201/524288:ℚ), (-15772481/16777216:ℚ)]

private def mixed_1110101111 : ℚ := (-111669/32768:ℚ)

private def form_1110101111 : CornerBilinear := cornerBilinearOf 2 shift_1110101111 mixed_1110101111

private theorem check_1110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101111) (cross:=mixed_1110101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101111) (ps:=profiles) box_1110101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw100,pw191,pw48] (by decide +kernel) (gx:=gap26Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_111010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010111 :=
  adaptiveCornerCheck_split box_111010111 false check_1110101110 check_1110101111

private theorem check_11101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw203 := cornerPower qLo qHi (16681363/16777216:ℚ) (9909598027959,9909598027962) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (14775917/16777216:ℚ) (8176450758245,8176450758259) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (8484461/16777216:ℚ) (3393903711576,3393903711603) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (6387309/16777216:ℚ) (2164031638250,2164031638275) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw12,pw104,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(6194911/4194304:ℚ), (1614683/2097152:ℚ), (-11981841/16777216:ℚ)]

private def mixed_1110110 : ℚ := (-46675/65536:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt40 pt30 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw57,pw40,pw207] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def box_111011100 : RayRectangle := box_11101110.half false false

private def pw208 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (16435467/16777216:ℚ) (9679074826747,9679074826752) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (15021813/16777216:ℚ) (8393163661736,8393163661749) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (6633205/16777216:ℚ) (2297553837595,2297553837621) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (4536053/16777216:ℚ) (1257983911051,1257983911071) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw208,pw104,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (4226223/4194304:ℚ) (10120885144008,10120885144012) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (3900241/4194304:ℚ) (8911794691365,8911794691375) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1540945/4194304:ℚ) (2045233851624,2045233851649) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1278801/4194304:ℚ) (1521899934999,1521899935021) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw208,pw124,![pw213,pw214,pw215,pw216]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw48.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011100 : Fin 3 → ℚ := ![(8199983/2097152:ℚ), (721745/524288:ℚ), (-21258311/16777216:ℚ)]

private def mixed_111011100 : ℚ := (-111147/32768:ℚ)

private def form_111011100 : CornerBilinear := cornerBilinearOf 2 shift_111011100 mixed_111011100

private theorem check_111011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011100) (cross:=mixed_111011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011100) (ps:=profiles) box_111011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw80,pw207,pw81] (by decide +kernel) (gx:=gap27Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111011101 : RayRectangle := box_11101110.half false true

private def pw217 := cornerPower qLo qHi (34315677/33554432:ℚ) (10361956911899,10361956911904) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (30696035/33554432:ℚ) (8683869489874,8683869489885) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (16015971/33554432:ℚ) (3096816023016,3096816023043) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (13918819/33554432:ℚ) (2479194135819,2479194135845) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw12,pw124,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw221.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw222 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_111011101 : Fin 3 → ℚ := ![(901387/1048576:ℚ), (152029/1048576:ℚ), (-516671/4194304:ℚ)]

private def mixed_111011101 : ℚ := (-14101/131072:ℚ)

private def form_111011101 : CornerBilinear := cornerBilinearOf 2 shift_111011101 mixed_111011101

private theorem check_111011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011101) (cross:=mixed_111011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011101) (ps:=profiles) box_111011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw68,pw222,pw52] (by decide +kernel) (gx:=gap28Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_11101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_split box_11101110 false check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def pw223 := cornerPower qLo qHi (34741521/33554432:ℚ) (10566502210346,10566502210353) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (32367343/33554432:ℚ) (9445102663047,9445102663054) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (11395823/33554432:ℚ) (1805701404953,1805701404977) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw208,pw0,![pw223,pw224,pw225,pw225]⟩

private def shift_111011110 : Fin 3 → ℚ := ![(229291/262144:ℚ), (2773/16384:ℚ), (-2268041/16777216:ℚ)]

private def mixed_111011110 : ℚ := (-20211/131072:ℚ)

private def form_111011110 : CornerBilinear := cornerBilinearOf 2 shift_111011110 mixed_111011110

private theorem check_111011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011110) (cross:=mixed_111011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011110) (ps:=profiles) box_111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw100,pw221,pw103] (by decide +kernel) (gx:=gap27Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_111011111 : RayRectangle := box_11101111.half false true

private def pw226 := cornerPower qLo qHi (2203923/2097152:ℚ) (10818875095002,10818875095010) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1990381/2097152:ℚ) (9205160171962,9205160171970) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (941805/2097152:ℚ) (2811627637140,2811627637167) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw226,pw227,pw228,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_111011111 : Fin 3 → ℚ := ![(1821569/2097152:ℚ), (162901/1048576:ℚ), (-557441/4194304:ℚ)]

private def mixed_111011111 : ℚ := (-7677/65536:ℚ)

private def form_111011111 : CornerBilinear := cornerBilinearOf 2 shift_111011111 mixed_111011111

private theorem check_111011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011111) (cross:=mixed_111011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011111) (ps:=profiles) box_111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw80,pw56,pw229] (by decide +kernel) (gx:=gap28Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_split box_11101111 false check_111011110 check_111011111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw230 := cornerPower qLo qHi (16504711/16777216:ℚ) (9743787219138,9743787219143) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (12855417/16777216:ℚ) (6557297360911,6557297360933) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (17049721/16777216:ℚ) (10258658810886,10258658810891) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw71,![pw230,pw231,pw232,pw231]⟩

private def shift_11110 : Fin 3 → ℚ := ![(1690357/2097152:ℚ), (836823/4194304:ℚ), (-4407833/16777216:ℚ)]

private def mixed_11110 : ℚ := (250405/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt30 pt11 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw27,pw69,pw51] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw233 := cornerPower qLo qHi (16204417/16777216:ℚ) (9464299748367,9464299748373) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (13155711/16777216:ℚ) (6801725945365,6801725945386) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (8961407/16777216:ℚ) (3701224753085,3701224753113) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw71,pw71,![pw233,pw234,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (34235129/33554432:ℚ) (10323433512124,10323433512130) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (28679431/33554432:ℚ) (7797192737667,7797192737683) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (24485127/33554432:ℚ) (6068785610705,6068785610728) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (20290823/33554432:ℚ) (4505723929809,4505723929836) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw71,pw104,![pw236,pw237,pw238,pw239]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(7501083/4194304:ℚ), (2061935/2097152:ℚ), (-14594185/16777216:ℚ)]

private def mixed_1111100 : ℚ := (-298513/262144:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt46 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw57,pw27,pw59] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw240 := cornerPower qLo qHi (4375927/4194304:ℚ) (10694966270772,10694966270780) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (3488393/4194304:ℚ) (7467037312413,7467037312431) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (4012681/4194304:ℚ) (9322420093392,9322420093400) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw104,![pw240,pw241,pw242,pw241]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(2311955/2097152:ℚ), (392977/1048576:ℚ), (-2981333/8388608:ℚ)]

private def mixed_1111101 : ℚ := (-171699/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw49,pw122,pw28] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def pw243 := cornerPower qLo qHi (36180543/33554432:ℚ) (11268554181879,11268554181891) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (30928321/33554432:ℚ) (8788253070566,8788253070577) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (22539713/33554432:ℚ) (5322505108710,5322505108736) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw71,pw0,![pw243,pw244,pw245,pw245]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(3639505/4194304:ℚ), (143927/1048576:ℚ), (-1087809/8388608:ℚ)]

private def mixed_1111110 : ℚ := (-11343/131072:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt51 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw80,pw89,pw29] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half false true

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw61,pw60,pw60,pw60]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(1834835/2097152:ℚ), (257875/2097152:ℚ), (-2266113/16777216:ℚ)]

private def mixed_1111111 : ℚ := (-35379/524288:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 2 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw68,pw80,pw57] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 7 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)]]

def coeffs : Fin 7 → Fin 3 → ℚ := ![![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)], ![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)], ![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)], ![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)], ![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)], ![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)], ![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 7, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip100101Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)], ![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)], ![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)], ![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)], ![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)], ![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)], ![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)], ![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 7 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)]]
      let A : Fin 7 → Fin 3 → ℚ := ![![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)], ![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)], ![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)], ![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)], ![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)], ![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)], ![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 7,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111101Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip100101Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

