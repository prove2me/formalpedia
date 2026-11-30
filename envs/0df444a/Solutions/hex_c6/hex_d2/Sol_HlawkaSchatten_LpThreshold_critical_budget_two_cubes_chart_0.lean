-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_two_cubes_chart_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T10:47:32.817206+00:00
-- url     : https://prove2.me/submissions/68ebc997-a8a0-420f-bdd9-baf0420ec6dc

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCentralCornerChart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1148635/4194304:ℚ), (34357/262144:ℚ), (-382583/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(7/20:ℚ), (27/80:ℚ), (3/16:ℚ), (1/8:ℚ)] ![(292143257/1000000000:ℚ), (44136353/125000000:ℚ), (354765919/1000000000:ℚ)],
  cornerProfileOf 0 ![(7/20:ℚ), (21/80:ℚ), (21/80:ℚ), (1/8:ℚ)] ![(327922867/1000000000:ℚ), (327922867/1000000000:ℚ), (172077133/500000000:ℚ)],
  cornerProfileOf 0 ![(7/20:ℚ), (21/80:ℚ), (3/16:ℚ), (1/5:ℚ)] ![(320111897/1000000000:ℚ), (335847377/1000000000:ℚ), (172020363/500000000:ℚ)],
  cornerProfileOf 0 ![(11/40:ℚ), (27/80:ℚ), (21/80:ℚ), (1/8:ℚ)] ![(163156769/500000000:ℚ), (170565973/500000000:ℚ), (83138629/250000000:ℚ)],
  cornerProfileOf 0 ![(11/40:ℚ), (27/80:ℚ), (3/16:ℚ), (1/5:ℚ)] ![(39578947/125000000:ℚ), (346081941/1000000000:ℚ), (337286483/1000000000:ℚ)],
  cornerProfileOf 0 ![(11/40:ℚ), (21/80:ℚ), (21/80:ℚ), (1/5:ℚ)] ![(335014151/1000000000:ℚ), (66343351/200000000:ℚ), (166634547/500000000:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (2587905/4194304:ℚ) (4651735555740,4651735555767) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (5800703/4194304:ℚ) (16718432991217,16718432991278) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5774733/16777216:ℚ) (1844439481289,1844439481313) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19391091/16777216:ℚ) (12579580665943,12579580665965) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (14163341/16777216:ℚ) (7645737367221,7645737367238) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1676757/4194304:ℚ) (2338213351320,2338213351346) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4614699/4194304:ℚ) (11634554305313,11634554305328) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (3773909/4194304:ℚ) (8458632915492,8458632915504) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (2130141/16777216:ℚ) (379646860830,379646860842) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14647075/16777216:ℚ) (8063737120307,8063737120322) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10518749/16777216:ℚ) (4771332189113,4771332189140) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (765609/4194304:ℚ) (674936465448,674936465463) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (3428695/4194304:ℚ) (7265517736686,7265517736705) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4959913/4194304:ℚ) (13043907304023,13043907304049) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (1514451/16777216:ℚ) (221086724426,221086724435) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9903059/16777216:ℚ) (4336326716624,4336326716652) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (6874157/16777216:ℚ) (2431231528922,2431231528949) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15262765/16777216:ℚ) (8607542096038,8607542096050) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw23 := cornerPower qLo qHi (6972579/33554432:ℚ) (828878009451,828878009467) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (34970461/33554432:ℚ) (10677077626333,10677077626341) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (32138403/33554432:ℚ) (9339435503670,9339435503678) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (316605/33554432:ℚ) (6167128969,6167128972) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (25482429/33554432:ℚ) (6465209576012,6465209576034) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (24849219/33554432:ℚ) (6212437201883,6212437201906) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (16460611/33554432:ℚ) (3234184965831,3234184965859) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw31.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw32 := cornerPower qLo qHi (598923/8388608:ℚ) (152450030434,152450030442) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (7789685/8388608:ℚ) (8892251749549,8892251749559) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (8987531/8388608:ℚ) (11155021742709,11155021742720) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (1223373/8388608:ℚ) (472893892576,472893892589) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5417677/8388608:ℚ) (5000948774826,5000948774852) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (7165235/8388608:ℚ) (7789226280668,7789226280684) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2970931/8388608:ℚ) (1929759238862,1929759238886) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def gap3Cap : ℚ := pw30.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw39 := cornerPower qLo qHi (307845/16777216:ℚ) (17696625622,17696625626) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (12275067/16777216:ℚ) (6094342944005,6094342944029) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8696453/16777216:ℚ) (3529287035050,3529287035078) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (12890757/16777216:ℚ) (6585891245793,6585891245814) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (3961197/33554432:ℚ) (338279848950,338279848961) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (20738413/33554432:ℚ) (4664267567720,4664267567747) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (21204627/33554432:ℚ) (4831549757166,4831549757193) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw45]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw46 := cornerPower qLo qHi (7605789/33554432:ℚ) (951314829613,951314829631) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (15994397/33554432:ℚ) (3090206948810,3090206948838) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (17560035/33554432:ℚ) (3583188786934,3583188786962) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (25948643/33554432:ℚ) (6653686431826,6653686431847) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw46,pw47,pw48,pw49]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw50 := cornerPower qLo qHi (5210097/67108864:ℚ) (174098932243,174098932250) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (47153137/67108864:ℚ) (5715759047968,5715759047992) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (53510159/67108864:ℚ) (6984398480483,6984398480503) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (28344335/67108864:ℚ) (2551096909902,2551096909929) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (12499281/67108864:ℚ) (696857573608,696857573623) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (37665105/67108864:ℚ) (4003380682462,4003380682489) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (46220975/67108864:ℚ) (5537706427853,5537706427878) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (37832367/67108864:ℚ) (4031594857209,4031594857237) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw59.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw60 := cornerPower qLo qHi (2134521/8388608:ℚ) (1142654624837,1142654624856) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4231673/8388608:ℚ) (3380526395324,3380526395352) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (6254087/8388608:ℚ) (6278792066168,6278792066191) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (4156935/8388608:ℚ) (3286385590003,3286385590030) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := pw58.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw58 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_leaf box_0011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt9 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw64 := cornerPower qLo qHi (5783493/33554432:ℚ) (616292020042,616292020056) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (18366405/33554432:ℚ) (3847463644860,3847463644887) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (19382331/33554432:ℚ) (4190191571324,4190191571352) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (23576635/33554432:ℚ) (5715784600522,5715784600546) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (16143873/67108864:ℚ) (1045368328314,1045368328333) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (32921089/67108864:ℚ) (3234164256836,3234164256864) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (42576383/67108864:ℚ) (4861762951844,4861762951870) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw68,pw69,pw70,pw70]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw71 := cornerPower qLo qHi (19788465/67108864:ℚ) (1443400850443,1443400850465) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (28177073/67108864:ℚ) (2527277767133,2527277767159) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (38931791/67108864:ℚ) (4218860776749,4218860776777) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (47320399/67108864:ℚ) (5747927467314,5747927467339) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw71,pw72,pw73,pw74]⟩

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt12 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw75 := cornerPower qLo qHi (29575449/134217728:ℚ) (909645451775,909645451793) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (71518489/134217728:ℚ) (3687097662410,3687097662438) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (96253671/134217728:ℚ) (5903956837513,5903956837537) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (71087847/134217728:ℚ) (3651971110969,3651971110997) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (36864633/134217728:ℚ) (1289790265884,1289790265905) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (62030457/134217728:ℚ) (2942475124488,2942475124515) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (88964487/134217728:ℚ) (5211184729317,5211184729343) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (80575879/134217728:ℚ) (4454148096723,4454148096750) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw84.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111100 : CornerCheck form profiles criticalQ box_001111100 :=
  cornerCheck_leaf box_001111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw85 := cornerPower qLo qHi (2590095/8388608:ℚ) (1552658770857,1552658770879) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (3638671/8388608:ℚ) (2661089198551,2661089198578) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (5798513/8388608:ℚ) (5569476665175,5569476665200) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (4749937/8388608:ℚ) (4059859572147,4059859572175) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw85,pw86,pw87,pw88]⟩

private def gap7Cap : ℚ := pw83.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111101 : CornerCheck form profiles criticalQ box_001111101 :=
  cornerCheck_leaf box_001111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt15 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw89 := cornerPower qLo qHi (44153817/134217728:ℚ) (1716777936777,1716777936800) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (52542425/134217728:ℚ) (2261752807555,2261752807581) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (81675303/134217728:ℚ) (4550857852999,4550857853026) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (90063911/134217728:ℚ) (5313624418788,5313624418814) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw58,![pw89,pw90,pw91,pw92]⟩

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt20 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw93 := cornerPower qLo qHi (40509225/134217728:ℚ) (1497662070580,1497662070603) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (57286441/134217728:ℚ) (2593865009526,2593865009553) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (85319895/134217728:ℚ) (4876895602097,4876895602124) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw93,pw94,pw95,pw95]⟩

private def pw96 := cornerPower qLo qHi (1408941/4194304:ℚ) (1774585450810,1774585450833) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1671085/4194304:ℚ) (2325689464789,2325689464815) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (2785363/4194304:ℚ) (5226709639428,5226709639454) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (2523219/4194304:ℚ) (4468799989116,4468799989144) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw58,pw15,![pw96,pw97,pw98,pw99]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt21 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw100 := cornerPower qLo qHi (85595337/268435456:ℚ) (1633957758811,1633957758834) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (110761161/268435456:ℚ) (2458427445286,2458427445312) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (174451511/268435456:ℚ) (5050684805137,5050684805163) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (166062903/268435456:ℚ) (4671202829231,4671202829258) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw58,pw83,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (92884521/268435456:ℚ) (1859928626691,1859928626716) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (101273129/268435456:ℚ) (2133108860340,2133108860365) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (167162327/268435456:ℚ) (4720313931691,4720313931718) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (175550935/268435456:ℚ) (5101227550154,5101227550180) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw83,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw109.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt25 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw110 := cornerPower qLo qHi (89239929/268435456:ℚ) (1745593375492,1745593375516) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (106017145/268435456:ℚ) (2293638912245,2293638912271) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (170806919/268435456:ℚ) (4884468434267,4884468434293) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw110,pw111,pw112,pw112]⟩

private def pw113 := cornerPower qLo qHi (5863551/16777216:ℚ) (1889604027984,1889604028008) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6387839/16777216:ℚ) (2164316248856,2164316248881) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (10913665/16777216:ℚ) (5058356087977,5058356088003) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (10389377/16777216:ℚ) (4678656234012,4678656234039) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw83,pw15,![pw113,pw114,pw115,pw116]⟩

private def gap9Cap : ℚ := pw108.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt24 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw117 := cornerPower qLo qHi (183056745/536870912:ℚ) (1817072113222,1817072113246) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (208222569/536870912:ℚ) (2228631363070,2228631363095) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (345425559/536870912:ℚ) (4971131647889,4971131647916) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (337036951/536870912:ℚ) (4781153601816,4781153601843) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw83,pw108,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (190345929/536870912:ℚ) (1933079569534,1933079569558) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (198734537/536870912:ℚ) (2069834823769,2069834823794) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (338136375/536870912:ℚ) (4805896658620,4805896658646) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (346524983/536870912:ℚ) (4996232526562,4996232526588) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw108,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap10Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw126.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw126 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def pw127 := cornerPower qLo qHi (3045669/8388608:ℚ) (2007266756866,2007266756890) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5342939/8388608:ℚ) (4892045602114,4892045602141) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw127,pw127,pw128,pw128]⟩

private def gap11Cap : ℚ := pw125.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw125 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_leaf box_0011111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw129 := cornerPower qLo qHi (145539/4194304:ℚ) (48580403297,48580403301) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2242691/4194304:ℚ) (3707351888346,3707351888374) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (6145917/4194304:ℚ) (18322626723972,18322626724050) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw129,pw130,pw129,pw131]⟩

private def pw132 := cornerPower qLo qHi (5159043/16777216:ℚ) (1542624658924,1542624658946) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (3229565/16777216:ℚ) (734241767456,734241767472) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (20006781/16777216:ℚ) (13218494320673,13218494320701) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw132,pw132,pw133,pw134]⟩

private def gap12Cap : ℚ := pw13.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw135 := cornerPower qLo qHi (1056687/4194304:ℚ) (1124764214187,1124764214207) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (7331921/4194304:ℚ) (24235117618945,24235117619092) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw135,pw135,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (8803635/16777216:ℚ) (3598477419530,3598477419558) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (415027/16777216:ℚ) (28413859548,28413859552) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (24750797/16777216:ℚ) (18520448338460,18520448338540) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw137,pw138,pw138,pw139]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half false false

private def pw140 := cornerPower qLo qHi (3336747/16777216:ℚ) (773237064667,773237064683) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (7531051/16777216:ℚ) (2809623440901,2809623440928) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (5051861/16777216:ℚ) (1492137927170,1492137927192) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (17634773/16777216:ℚ) (10822171273160,10822171273169) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (11250381/33554432:ℚ) (1769311410576,1769311410600) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (13915443/33554432:ℚ) (2478241122947,2478241122973) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (30692659/33554432:ℚ) (8682355794564,8682355794575) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw144,pw144,pw145,pw146]⟩

private def gap14Cap : ℚ := pw30.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt12 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half false true

private def pw147 := cornerPower qLo qHi (14894973/33554432:ℚ) (2760371945454,2760371945480) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (6506365/33554432:ℚ) (742770312571,742770312587) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (10270851/33554432:ℚ) (1531446718730,1531446718753) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (35436675/33554432:ℚ) (10903564158320,10903564158329) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw147,pw148,pw149,pw150]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt37 pt33 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 false check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def box_01101000 : RayRectangle := box_0110100.half false false

private def pw151 := cornerPower qLo qHi (9428085/33554432:ℚ) (1337113663401,1337113663423) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (13622389/33554432:ℚ) (2396031636095,2396031636121) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (15737739/33554432:ℚ) (3011981905135,3011981905163) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (28320651/33554432:ℚ) (7643157454923,7643157454940) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (23433057/67108864:ℚ) (1886904403815,1886904403839) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (35287199/67108864:ℚ) (3610252587363,3610252587391) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (52064415/67108864:ℚ) (6687680033202,6687680033223) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw155,pw155,pw156,pw157]⟩

private def gap16Cap : ℚ := pw58.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw58 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt18 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half false true

private def pw158 := cornerPower qLo qHi (27077649/67108864:ℚ) (2372777537290,2372777537316) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (18689041/67108864:ℚ) (1318378523209,1318378523230) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (31642607/67108864:ℚ) (3037369659176,3037369659204) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (56808431/67108864:ℚ) (7678932885680,7678932885697) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw158,pw159,pw160,pw161]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw59.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt37 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 false check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw162 := cornerPower qLo qHi (51443001/134217728:ℚ) (2187203198352,2187203198377) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (43054393/134217728:ℚ) (1649519840136,1649519840159) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (74386119/134217728:ℚ) (3924150088546,3924150088574) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (99551943/134217728:ℚ) (6227805498400,6227805498422) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw162,pw163,pw164,pw165]⟩

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt22 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw166 := cornerPower qLo qHi (47798409/134217728:ℚ) (1946742249046,1946742249070) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (78030711/134217728:ℚ) (4233222418895,4233222418923) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (94807927/134217728:ℚ) (5764023835327,5764023835351) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw166,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (100173705/268435456:ℚ) (2096522454197,2096522454222) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (91785097/268435456:ℚ) (1825156716799,1825156716822) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (159873143/268435456:ℚ) (4398265281170,4398265281197) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (185038967/268435456:ℚ) (5545069782588,5545069782613) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw58,pw83,![pw169,pw170,pw171,pw172]⟩

private def gap18Cap : ℚ := pw83.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt26 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def box_011010101010 : RayRectangle := box_01101010101.half false false

private def box_0110101010100 : RayRectangle := box_011010101010.half true false

private def pw173 := cornerPower qLo qHi (96529113/268435456:ℚ) (1976919016372,1976919016396) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (163517735/268435456:ℚ) (4558239839555,4558239839582) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (180294951/268435456:ℚ) (5321440673216,5321440673242) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw173,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (197635113/536870912:ℚ) (2051715468887,2051715468912) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (189246505/536870912:ℚ) (1915412868551,1915412868575) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (330847191/536870912:ℚ) (4642732313003,4642732313030) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (356013015/536870912:ℚ) (5214784323315,5214784323340) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw83,pw108,![pw176,pw177,pw178,pw179]⟩

private def gap19Cap : ℚ := pw108.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010100 : CornerCheck form profiles criticalQ box_0110101010100 :=
  cornerCheck_leaf box_0110101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt30 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0110101010101 : RayRectangle := box_011010101010.half true true

private def pw180 := cornerPower qLo qHi (6319125/16777216:ℚ) (2127532127040,2127532127065) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (5794837/16777216:ℚ) (1854627171842,1854627171866) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (10458091/16777216:ℚ) (4727796147710,4727796147737) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (10982379/16777216:ℚ) (5108927063075,5108927063101) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw83,pw15,![pw180,pw181,pw182,pw183]⟩

private theorem check_0110101010101 : CornerCheck form profiles criticalQ box_0110101010101 :=
  cornerCheck_leaf box_0110101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_011010101010 : CornerCheck form profiles criticalQ box_011010101010 :=
  cornerCheck_split box_011010101010 true check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half false true

private def pw184 := cornerPower qLo qHi (204591/524288:ℚ) (2250360769546,2250360769571) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (171823/524288:ℚ) (1706489832540,1706489832563) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (319697/524288:ℚ) (4565626240983,4565626241010) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (352465/524288:ℚ) (5329261167126,5329261167152) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw58,pw15,![pw184,pw185,pw186,pw187]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw109.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw109 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101011 : CornerCheck form profiles criticalQ box_011010101011 :=
  cornerCheck_leaf box_011010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt47 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_split box_01101010101 false check_011010101010 check_011010101011

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw188 := cornerPower qLo qHi (3501243/8388608:ℚ) (2503560032317,2503560032344) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (2452667/8388608:ℚ) (1424126921206,1424126921227) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4887365/8388608:ℚ) (4247602065941,4247602065968) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (5935941/8388608:ℚ) (5780136810186,5780136810210) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw188,pw189,pw190,pw191]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw84.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw192 := cornerPower qLo qHi (3956817/8388608:ℚ) (3039184741405,3039184741432) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1859665/8388608:ℚ) (918396181503,918396181520) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (4431791/8388608:ℚ) (3637391472992,3637391473019) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (6528943/8388608:ℚ) (6721737526267,6721737526288) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw192,pw193,pw194,pw195]⟩

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt49 pt41 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw196 := cornerPower qLo qHi (4867965/8388608:ℚ) (4220909827703,4220909827730) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (673661/8388608:ℚ) (183684371678,183684371686) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (3520643/8388608:ℚ) (2525582155657,2525582155684) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (7714947/8388608:ℚ) (8757408175177,8757408175188) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw196,pw197,pw198,pw199]⟩

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt50 pt38 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw200 := cornerPower qLo qHi (6690261/8388608:ℚ) (6986866474561,6986866474581) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1698347/8388608:ℚ) (795370371566,795370371583) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (10086955/8388608:ℚ) (13393936560934,13393936560963) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw200,pw201,pw201,pw202]⟩

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt51 pt35 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw203 := cornerPower qLo qHi (2181195/33554432:ℚ) (131389816981,131389816987) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (27347019/33554432:ℚ) (7230895599038,7230895599057) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (39761845/33554432:ℚ) (13086939791699,13086939791726) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw203,pw204,pw205,pw203]⟩

private def pw206 := cornerPower qLo qHi (9470379/33554432:ℚ) (1346633109600,1346633109621) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (17858987/33554432:ℚ) (3680355357632,3680355357660) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (32472661/33554432:ℚ) (9493859346606,9493859346612) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (7306837/33554432:ℚ) (892734619429,892734619446) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw206,pw207,pw208,pw209]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt53 pt9 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw210 := cornerPower qLo qHi (3379041/16777216:ℚ) (788828690504,788828690521) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (11767649/16777216:ℚ) (5699909036662,5699909036686) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (21786783/16777216:ℚ) (15130413101657,15130413101702) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw210,pw211,pw212,pw210]⟩

private def pw213 := cornerPower qLo qHi (7023633/16777216:ℚ) (2515553831922,2515553831948) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (18142191/16777216:ℚ) (11319856485531,11319856485543) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1364975/16777216:ℚ) (187513469294,187513469302) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw213,pw213,pw214,pw215]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt55 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw216 := cornerPower qLo qHi (14363871/67108864:ℚ) (868668965833,868668965850) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (39529695/67108864:ℚ) (4322014183062,4322014183090) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (61133601/67108864:ℚ) (8625994218710,8625994218721) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (19190561/67108864:ℚ) (1374890859835,1374890859857) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (21653055/67108864:ℚ) (1664831173677,1664831173700) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (30041663/67108864:ℚ) (2797431497505,2797431497532) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (53844417/67108864:ℚ) (7053674931009,7053674931028) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (28678593/67108864:ℚ) (2598943879345,2598943879372) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw220,pw221,pw222,pw223]⟩

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt57 pt15 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw224 := cornerPower qLo qHi (13114971/33554432:ℚ) (2256123900106,2256123900132) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (28828069/33554432:ℚ) (7861339381893,7861339381909) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (12050853/33554432:ℚ) (1972950977024,1972950977048) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw224,pw224,pw225,pw226]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt54 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def pw227 := cornerPower qLo qHi (38729223/134217728:ℚ) (1394707220812,1394707220834) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (63895047/134217728:ℚ) (3083890332752,3083890332780) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (103877113/134217728:ℚ) (6662074798292,6662074798314) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (61934073/134217728:ℚ) (2935231860751,2935231860778) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (46018407/134217728:ℚ) (1833096481140,1833096481164) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (54407015/134217728:ℚ) (2390281534758,2390281534784) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (96587929/134217728:ℚ) (5936485585531,5936485585555) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (71422105/134217728:ℚ) (3679225047721,3679225047749) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw231,pw232,pw233,pw234]⟩

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_leaf box_100101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt60 pt21 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw235 := cornerPower qLo qHi (25297647/67108864:ℚ) (2130353972279,2130353972304) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (50199825/67108864:ℚ) (6312066977422,6312066977445) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (33422609/67108864:ℚ) (3312601416839,3312601416867) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw235,pw235,pw236,pw237]⟩

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_leaf box_100101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt58 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw238 := cornerPower qLo qHi (49662999/134217728:ℚ) (2068472443652,2068472443677) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (92943337/134217728:ℚ) (5585386925354,5585386925379) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (76166121/134217728:ℚ) (4074019242633,4074019242661) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw238,pw238,pw239,pw240]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt61 pt24 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw241 := cornerPower qLo qHi (94749111/268435456:ℚ) (1919452436905,1919452436929) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (103137719/268435456:ℚ) (2195690603482,2195690603508) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (182074953/268435456:ℚ) (5404950137041,5404950137066) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (156909129/268435456:ℚ) (4269725472661,4269725472688) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw58,pw83,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (98393703/268435456:ℚ) (2037784789813,2037784789838) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (178430361/268435456:ℚ) (5234478484517,5234478484542) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (161653145/268435456:ℚ) (4476132593029,4476132593056) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw245,pw245,pw246,pw247]⟩

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt64 pt28 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def pw248 := cornerPower qLo qHi (192210519/536870912:ℚ) (1963178378940,1963178378965) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (200599127/536870912:ℚ) (2100698900089,2100698900114) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (353049001/536870912:ℚ) (5146139203999,5146139204025) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (327883177/536870912:ℚ) (4576980983144,4576980983171) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw83,pw108,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (199499703/536870912:ℚ) (2082480018607,2082480018632) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (191111095/536870912:ℚ) (1945410357399,1945410357424) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (345759817/536870912:ℚ) (4978758133931,4978758133958) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (337371209/536870912:ℚ) (4788671248675,4788671248702) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw108,![pw252,pw253,pw254,pw255]⟩

private def gap22Cap : ℚ := pw125.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw125 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101010 : CornerCheck form profiles criticalQ box_1001010101010 :=
  cornerCheck_leaf box_1001010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt66 pt31 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def pw256 := cornerPower qLo qHi (102038295/268435456:ℚ) (2158709517161,2158709517187) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (93649687/268435456:ℚ) (1884271483046,1884271483070) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (174785769/268435456:ℚ) (5066031666961,5066031666987) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (166397161/268435456:ℚ) (4686114023623,4686114023650) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw15,pw83,![pw256,pw257,pw258,pw259]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw126.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw126 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101011 : CornerCheck form profiles criticalQ box_1001010101011 :=
  cornerCheck_leaf box_1001010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt65 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw260 := cornerPower qLo qHi (51485295/134217728:ℚ) (2190053986842,2190053986868) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (47290991/134217728:ℚ) (1914088929958,1914088929982) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (91121041/134217728:ℚ) (5412815682710,5412815682735) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (78538129/134217728:ℚ) (4276935846830,4276935846857) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw83,pw58,![pw260,pw261,pw262,pw263]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt63 pt65 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def pw264 := cornerPower qLo qHi (53307591/134217728:ℚ) (2314179429282,2314179429308) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (44918983/134217728:ℚ) (1764170587362,1764170587386) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (89298745/134217728:ℚ) (5242251587418,5242251587444) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (80910137/134217728:ℚ) (4483469632877,4483469632904) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw58,![pw264,pw265,pw266,pw267]⟩

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_leaf box_100101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt69 pt68 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw268 := cornerPower qLo qHi (27119943/67108864:ℚ) (2378654353870,2378654353896) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (22925639/67108864:ℚ) (1822555943796,1822555943820) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (48377529/67108864:ℚ) (5952774684168,5952774684192) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (35794617/67108864:ℚ) (3692880042921,3692880042949) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw268,pw269,pw270,pw271]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt62 pt63 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw272 := cornerPower qLo qHi (28031091/67108864:ℚ) (2506556498670,2506556498697) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (21739635/67108864:ℚ) (1675394359489,1675394359512) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (47466381/67108864:ℚ) (5776057659587,5776057659612) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (36980621/67108864:ℚ) (3888684333246,3888684333274) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw83,pw30,![pw272,pw273,pw274,pw275]⟩

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_leaf box_10010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt71 pt69 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def pw276 := cornerPower qLo qHi (28942239/67108864:ℚ) (2636914171123,2636914171149) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (20553631/67108864:ℚ) (1532856534129,1532856534152) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (46555233/67108864:ℚ) (5601313929850,5601313929875) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (38166625/67108864:ℚ) (4088197099662,4088197099690) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw276,pw277,pw278,pw279]⟩

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_leaf box_10010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt72 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw280 := cornerPower qLo qHi (14937267/33554432:ℚ) (2772805234363,2772805234390) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (10742963/33554432:ℚ) (1644510446756,1644510446779) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (27005773/33554432:ℚ) (7088407706603,7088407706623) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (14422861/33554432:ℚ) (2622990214107,2622990214133) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw280,pw281,pw282,pw283]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt62 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw284 := cornerPower qLo qHi (15848415/33554432:ℚ) (3045623298528,3045623298555) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (9556959/33554432:ℚ) (1366197970294,1366197970315) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (26094625/33554432:ℚ) (6713112834978,6713112834999) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (15608865/33554432:ℚ) (2972983062820,2972983062847) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw58,pw13,![pw284,pw285,pw286,pw287]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt74 pt71 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw288 := cornerPower qLo qHi (16759563/33554432:ℚ) (3327776048348,3327776048376) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (8370955/33554432:ℚ) (1107407395469,1107407395489) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (25183477/33554432:ℚ) (6345406754819,6345406754842) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (16794869/33554432:ℚ) (3338894039864,3338894039892) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw288,pw289,pw290,pw291]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt75 pt73 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw292 := cornerPower qLo qHi (8845929/16777216:ℚ) (3625916143519,3625916143547) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (4651625/16777216:ℚ) (1309161724320,1309161724341) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (16319895/16777216:ℚ) (9571421261396,9571421261402) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3736983/16777216:ℚ) (925314569963,925314569981) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw292,pw293,pw294,pw295]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt56 pt59 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw296 := cornerPower qLo qHi (9757077/16777216:ℚ) (4235450085925,4235450085952) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (3465621/16777216:ℚ) (821103002429,821103002446) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (15408747/16777216:ℚ) (8738392740790,8738392740801) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (4922987/16777216:ℚ) (1432258488871,1432258488892) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw296,pw297,pw298,pw299]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw300 := cornerPower qLo qHi (10668225/16777216:ℚ) (4879242716716,4879242716742) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2279617/16777216:ℚ) (422729506298,422729506310) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (14497599/16777216:ℚ) (7933697455317,7933697455332) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (6108991/16777216:ℚ) (2016494547278,2016494547303) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw300,pw301,pw302,pw303]⟩

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_leaf box_1001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt78 pt76 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw304 := cornerPower qLo qHi (994491/2097152:ℚ) (3064969123569,3064969123597) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (3199813/2097152:ℚ) (19535845051896,19535845051987) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw304,pw304,pw305,pw304]⟩

private def pw306 := cornerPower qLo qHi (1450065/2097152:ℚ) (5572136458653,5572136458678) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (401489/2097152:ℚ) (727890839726,727890839742) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2744239/2097152:ℚ) (15314787566157,15314787566204) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw306,pw307,pw308,pw307]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt80 pt56 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw309 := cornerPower qLo qHi (419463/524288:ℚ) (7021901971450,7021901971470) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (26247/524288:ℚ) (86850380795,86850380801) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (629113/524288:ℚ) (13349458130625,13349458130654) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw309,pw310,pw311,pw310]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw312 := cornerPower qLo qHi (1905639/2097152:ℚ) (8591768290345,8591768290357) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (191513/2097152:ℚ) (225185184330,225185184339) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (2288665/2097152:ℚ) (11485581892360,11485581892374) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw312,pw313,pw314,pw313]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt82 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def pw315 := cornerPower qLo qHi (206788887/536870912:ℚ) (2204359341614,2204359341640) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (181623063/536870912:ℚ) (1794568036703,1794568036726) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (338470633/536870912:ℚ) (4813428633588,4813428633614) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (346859241/536870912:ℚ) (5003873195562,5003873195588) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw83,pw108,![pw315,pw316,pw317,pw318]⟩

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_leaf box_1100000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt67 pt47 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def pw319 := cornerPower qLo qHi (105682887/268435456:ℚ) (2282187767649,2282187767675) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (88905671/268435456:ℚ) (1735241753985,1735241754008) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (171141177/268435456:ℚ) (4899627103881,4899627103908) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw319,pw320,pw321,pw321]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt68 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw322 := cornerPower qLo qHi (109327479/268435456:ℚ) (2408182606446,2408182606472) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (84161655/268435456:ℚ) (1590793453616,1590793453639) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (167496585/268435456:ℚ) (4735282736579,4735282736606) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (175885193/268435456:ℚ) (5116630860965,5116630860991) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw58,pw83,![pw322,pw323,pw324,pw325]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt85 pt48 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw326 := cornerPower qLo qHi (55129887/134217728:ℚ) (2440812300592,2440812300618) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (42546975/134217728:ℚ) (1618813867610,1618813867633) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (87476449/134217728:ℚ) (5073711540384,5073711540410) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (83282145/134217728:ℚ) (4693576196237,4693576196264) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw83,pw58,![pw326,pw327,pw328,pw329]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt70 pt85 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw330 := cornerPower qLo qHi (56952183/134217728:ℚ) (2569917853916,2569917853942) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (40174967/134217728:ℚ) (1478122720659,1478122720681) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (85654153/134217728:ℚ) (4907212937810,4907212937836) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw330,pw331,pw332,pw332]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt87 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw333 := cornerPower qLo qHi (60596775/134217728:ℚ) (2835415843898,2835415843925) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (35430951/134217728:ℚ) (1211196979186,1211196979206) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (82009561/134217728:ℚ) (4580412280971,4580412280998) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (90398169/134217728:ℚ) (5344914866874,5344914866899) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw333,pw334,pw335,pw336]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt88 pt49 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def pw337 := cornerPower qLo qHi (29853387/67108864:ℚ) (2769694978985,2769694979012) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (19367627/67108864:ℚ) (1395051469557,1395051469578) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (45644085/67108864:ℚ) (5428559434313,5428559434338) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (39352629/67108864:ℚ) (4291370060582,4291370060609) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw83,pw30,![pw337,pw338,pw339,pw340]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt73 pt87 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw341 := cornerPower qLo qHi (30764535/67108864:ℚ) (2904867942286,2904867942313) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (18181623/67108864:ℚ) (1262097463462,1262097463482) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (44732937/67108864:ℚ) (5257810560046,5257810560071) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (40538633/67108864:ℚ) (4498157012778,4498157012805) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw341,pw342,pw343,pw344]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt90 pt88 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw345 := cornerPower qLo qHi (32586831/67108864:ℚ) (3182272874986,3182272875013) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (15809615/67108864:ℚ) (1011271281004,1011271281023) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (42910641/67108864:ℚ) (4922397595136,4922397595162) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw345,pw346,pw347,pw347]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt91 pt89 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw348 := cornerPower qLo qHi (36231423/67108864:ℚ) (3764560338604,3764560338632) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (11065599/67108864:ℚ) (574491350284,574491350298) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (39266049/67108864:ℚ) (4276415310854,4276415310881) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (47654657/67108864:ℚ) (5812412531935,5812412531959) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw348,pw349,pw350,pw351]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt92 pt50 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw352 := cornerPower qLo qHi (17670711/33554432:ℚ) (3619049252007,3619049252035) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (7184951/33554432:ℚ) (869247121061,869247121078) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (24272329/33554432:ℚ) (5985402271596,5985402271620) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (17980873/33554432:ℚ) (3720245996416,3720245996444) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw58,pw13,![pw352,pw353,pw354,pw355]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt76 pt91 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw356 := cornerPower qLo qHi (18581859/33554432:ℚ) (3919244571628,3919244571656) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (5998947/33554432:ℚ) (653075473134,653075473149) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (23361181/33554432:ℚ) (5633218121906,5633218121931) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (19166877/33554432:ℚ) (4116607307251,4116607307279) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw356,pw357,pw358,pw359]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt94 pt92 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw360 := cornerPower qLo qHi (20404155/33554432:ℚ) (4545676507747,4545676507775) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (3626939/33554432:ℚ) (294167000691,294167000701) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (21538885/33554432:ℚ) (4952818818687,4952818818713) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw360,pw361,pw362,pw362]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt95 pt93 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw363 := cornerPower qLo qHi (24048747/33554432:ℚ) (5898252834903,5898252834926) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (1117077/33554432:ℚ) (45493941269,45493941274) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (17894293/33554432:ℚ) (3691893912406,3691893912434) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (26282901/33554432:ℚ) (6790043848129,6790043848150) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw363,pw364,pw365,pw366]⟩

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_leaf box_110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt96 pt51 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw367 := cornerPower qLo qHi (11579373/16777216:ℚ) (5556045557453,5556045557478) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (1093613/16777216:ℚ) (131966087598,131966087605) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (13586451/16777216:ℚ) (7158061953503,7158061953522) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (7294995/16777216:ℚ) (2671327598085,2671327598112) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw367,pw368,pw369,pw370]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt79 pt95 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw371 := cornerPower qLo qHi (12490521/16777216:ℚ) (6264752930925,6264752930947) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (92391/16777216:ℚ) (2626798154,2626798157) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (12675303/16777216:ℚ) (6412280550782,6412280550804) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (8480999/16777216:ℚ) (3391709040309,3391709040337) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw371,pw372,pw373,pw374]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt98 pt96 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw375 := cornerPower qLo qHi (14312817/16777216:ℚ) (7774023785618,7774023785635) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (2464399/16777216:ℚ) (478312989410,478312989423) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (10853007/16777216:ℚ) (5013868511574,5013868511601) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw375,pw376,pw377,pw377]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw378 := cornerPower qLo qHi (17957409/16777216:ℚ) (11137663220283,11137663220294) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (7208415/16777216:ℚ) (2621252011285,2621252011312) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (15597023/16777216:ℚ) (8908226837363,8908226837373) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw378,pw379,pw379,pw380]⟩

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_leaf box_1101 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt100 pt52 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def pw381 := cornerPower qLo qHi (1066713/1048576:ℚ) (10275531263171,10275531263176) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (244007/1048576:ℚ) (991757524824,991757524843) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (1030439/1048576:ℚ) (9727242596305,9727242596310) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw381,pw382,pw383,pw382]⟩

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_leaf box_11100 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt83 pt99 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half false true

private def pw384 := cornerPower qLo qHi (2361213/2097152:ℚ) (12067961067680,12067961067698) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (784515/2097152:ℚ) (2104629200177,2104629200202) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1833091/2097152:ℚ) (8079146175375,8079146175390) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw384,pw385,pw386,pw385]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt102 pt100 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pw387 := cornerPower qLo qHi (2816787/2097152:ℚ) (15961433468351,15961433468404) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1377517/2097152:ℚ) (5136793793766,5136793793792) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw387,pw388,pw388,pw388]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt103 pt101 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(7/20:ℚ), (27/80:ℚ), (3/16:ℚ), (1/8:ℚ)], ![(7/20:ℚ), (21/80:ℚ), (21/80:ℚ), (1/8:ℚ)], ![(7/20:ℚ), (21/80:ℚ), (3/16:ℚ), (1/5:ℚ)], ![(11/40:ℚ), (27/80:ℚ), (21/80:ℚ), (1/8:ℚ)], ![(11/40:ℚ), (27/80:ℚ), (3/16:ℚ), (1/5:ℚ)], ![(11/40:ℚ), (21/80:ℚ), (21/80:ℚ), (1/5:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(292143257/1000000000:ℚ), (44136353/125000000:ℚ), (354765919/1000000000:ℚ)], ![(327922867/1000000000:ℚ), (327922867/1000000000:ℚ), (172077133/500000000:ℚ)], ![(320111897/1000000000:ℚ), (335847377/1000000000:ℚ), (172020363/500000000:ℚ)], ![(163156769/500000000:ℚ), (170565973/500000000:ℚ), (83138629/250000000:ℚ)], ![(39578947/125000000:ℚ), (346081941/1000000000:ℚ), (337286483/1000000000:ℚ)], ![(335014151/1000000000:ℚ), (66343351/200000000:ℚ), (166634547/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCentralCornerChart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHigherCornerChart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1659925/4194304:ℚ), (1289305/4194304:ℚ), (351913/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(23/50:ℚ), (13/50:ℚ), (4/25:ℚ), (3/25:ℚ)] ![(67563823/250000000:ℚ), (69696627/200000000:ℚ), (381261573/1000000000:ℚ)],
  cornerProfileOf 0 ![(23/50:ℚ), (9/50:ℚ), (6/25:ℚ), (3/25:ℚ)] ![(331332509/1000000000:ℚ), (289037063/1000000000:ℚ), (94907607/250000000:ℚ)],
  cornerProfileOf 0 ![(23/50:ℚ), (9/50:ℚ), (4/25:ℚ), (1/5:ℚ)] ![(328487623/1000000000:ℚ), (345879547/1000000000:ℚ), (32563283/100000000:ℚ)],
  cornerProfileOf 0 ![(19/50:ℚ), (13/50:ℚ), (6/25:ℚ), (3/25:ℚ)] ![(313592571/1000000000:ℚ), (162419981/500000000:ℚ), (361567467/1000000000:ℚ)],
  cornerProfileOf 0 ![(19/50:ℚ), (13/50:ℚ), (4/25:ℚ), (1/5:ℚ)] ![(39761161/125000000:ℚ), (86642919/250000000:ℚ), (83834759/250000000:ℚ)],
  cornerProfileOf 0 ![(19/50:ℚ), (9/50:ℚ), (6/25:ℚ), (1/5:ℚ)] ![(340913947/1000000000:ℚ), (326803641/1000000000:ℚ), (83070603/250000000:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (4213011/8388608:ℚ) (3356927671269,3356927671297) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (12564205/8388608:ℚ) (18970288072654,18970288072739) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4583631/16777216:ℚ) (1278961255330,1278961255351) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20582193/16777216:ℚ) (13826106422528,13826106422561) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12972239/16777216:ℚ) (6651993804737,6651993804759) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (5521023/16777216:ℚ) (1717663403574,1717663403597) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (19644801/16777216:ℚ) (12841444963387,12841444963412) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (13909631/16777216:ℚ) (7429802301426,7429802301444) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (209829/2097152:ℚ) (260262093898,260262093907) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (1887323/2097152:ℚ) (8461251219305,8461251219318) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1258405/2097152:ℚ) (4450822776242,4450822776269) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (327003/2097152:ℚ) (525788838124,525788838137) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (1770149/2097152:ℚ) (7643898756461,7643898756478) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (2424155/2097152:ℚ) (12581790366390,12581790366413) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (1226367/16777216:ℚ) (158243175749,158243175756) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9614975/16777216:ℚ) (4138098878695,4138098878723) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7162241/16777216:ℚ) (2594689425903,2594689425930) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15550849/16777216:ℚ) (8866464030082,8866464030092) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw23 := cornerPower qLo qHi (92655/2097152:ℚ) (71245024574,71245024579) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2004497/2097152:ℚ) (9308847294347,9308847294354) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2189807/2097152:ℚ) (10709252199509,10709252199516) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (2163759/16777216:ℚ) (389187073683,389187073695) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (10552367/16777216:ℚ) (4795524203051,4795524203077) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (14613457/16777216:ℚ) (8034422478890,8034422478905) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6224849/16777216:ℚ) (2077443843640,2077443843665) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw30 := cornerPower qLo qHi (485127/33554432:ℚ) (12129315665,12129315668) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (25650951/33554432:ℚ) (6533107397581,6533107397602) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (24680697/33554432:ℚ) (6145793094622,6145793094645) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (16292089/33554432:ℚ) (3181862253955,3181862253982) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (6295125/33554432:ℚ) (704913100679,704913100694) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (14683733/33554432:ℚ) (2698582501708,2698582501734) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (18870699/33554432:ℚ) (4016240906533,4016240906561) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (27259307/33554432:ℚ) (7194171400881,7194171400900) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw40 := cornerPower qLo qHi (1695063/16777216:ℚ) (264311378500,264311378509) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (10083671/16777216:ℚ) (4462341917076,4462341917104) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (10887849/16777216:ℚ) (5039404480549,5039404480575) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw40,pw41,pw42,pw42]⟩

private def pw43 := cornerPower qLo qHi (7232517/33554432:ℚ) (878385610501,878385610518) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (15621125/33554432:ℚ) (2976685010873,2976685010900) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (26321915/33554432:ℚ) (6806025704469,6806025704489) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (17933307/33554432:ℚ) (3704659796880,3704659796908) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw38.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw47 := cornerPower qLo qHi (10622643/67108864:ℚ) (538471283844,538471283858) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (35788467/67108864:ℚ) (3691874455661,3691874455688) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (48097613/67108864:ℚ) (5898275964454,5898275964478) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (39709005/67108864:ℚ) (4353128600273,4353128600301) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (16432641/67108864:ℚ) (1075159683645,1075159683664) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (24821249/67108864:ℚ) (2067119254856,2067119254880) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (42287615/67108864:ℚ) (4809603875729,4809603875755) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (50676223/67108864:ℚ) (6407272145920,6407272145942) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw57 := cornerPower qLo qHi (6763821/33554432:ℚ) (789890685083,789890685099) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (15152429/33554432:ℚ) (2836375644912,2836375644939) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (22596307/33554432:ℚ) (5343702176857,5343702176883) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw57,pw58,pw59,pw59]⟩

private def pw60 := cornerPower qLo qHi (17370033/67108864:ℚ) (1173977869013,1173977869033) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (25758641/67108864:ℚ) (2192210951457,2192210951483) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (49738831/67108864:ℚ) (6220441948497,6220441948520) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (41350223/67108864:ℚ) (4641722431170,4641722431197) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw64 := cornerPower qLo qHi (30897675/134217728:ℚ) (974939463016,974939463035) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (56063499/134217728:ℚ) (2506649827378,2506649827404) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (94931445/134217728:ℚ) (5775930655293,5775930655317) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (86542837/134217728:ℚ) (4988153618654,4988153618680) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (36707673/134217728:ℚ) (1281097145887,1281097145907) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (45096281/134217728:ℚ) (1775219875414,1775219875438) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (89121447/134217728:ℚ) (5225764535996,5225764536022) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (97510055/134217728:ℚ) (6026564932776,6026564932800) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw74 := cornerPower qLo qHi (16901337/67108864:ℚ) (1124167997326,1124167997346) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (25289945/67108864:ℚ) (2129326061378,2129326061403) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (46013223/67108864:ℚ) (5498307594492,5498307594517) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw74,pw75,pw76,pw76]⟩

private def pw77 := cornerPower qLo qHi (37645065/134217728:ℚ) (1333335064163,1333335064184) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (46033673/134217728:ℚ) (1834060399221,1834060399245) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (96572663/134217728:ℚ) (5934998517848,5934998517872) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (88184055/134217728:ℚ) (5138914944548,5138914944574) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw77,pw78,pw79,pw80]⟩

private def gap7Cap : ℚ := pw72.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt15 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def pw81 := cornerPower qLo qHi (2534379/8388608:ℚ) (1500055838308,1500055838330) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (5854229/8388608:ℚ) (5654534411696,5654534411721) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw81,pw81,pw82,pw82]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw83 := cornerPower qLo qHi (288975/16777216:ℚ) (16008426271,16008426274) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (8677583/16777216:ℚ) (3517157059456,3517157059484) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (24876849/16777216:ℚ) (18670167371237,18670167371319) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw83,pw84,pw83,pw85]⟩

private def pw86 := cornerPower qLo qHi (2065683/8388608:ℚ) (1084801449020,1084801449039) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2128621/8388608:ℚ) (1137652734406,1137652734425) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (10517229/8388608:ℚ) (14310718325085,14310718325123) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw86,pw86,pw87,pw88]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw89 := cornerPower qLo qHi (1596987/8388608:ℚ) (721458261230,721458261246) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (15180229/8388608:ℚ) (25601652050598,25601652050763) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw89,pw89,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (7036365/16777216:ℚ) (2522785151698,2522785151725) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1352243/16777216:ℚ) (184748849515,184748849523) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (26518067/16777216:ℚ) (20659764323598,20659764323702) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw91,pw92,pw92,pw93]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw94 := cornerPower qLo qHi (12105123/33554432:ℚ) (1987051935187,1987051935212) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (3716515/33554432:ℚ) (305764908977,305764908988) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (13060701/33554432:ℚ) (2241344793526,2241344793551) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (38226525/33554432:ℚ) (12295113398337,12295113398357) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw94,pw95,pw96,pw97]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt9 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw98 := cornerPower qLo qHi (2300031/8388608:ℚ) (1286235461476,1286235461497) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (3991425/8388608:ℚ) (3081423862257,3081423862284) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (8185729/8388608:ℚ) (9619396507420,9619396507425) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw98,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (22242639/67108864:ℚ) (1737249397083,1737249397107) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (13854031/67108864:ℚ) (820309571778,820309571795) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (36477617/67108864:ℚ) (3805184722640,3805184722668) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (61643441/67108864:ℚ) (8740292294268,8740292294279) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw101,pw102,pw103,pw104]⟩

private def gap10Cap : ℚ := pw38.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw105 := cornerPower qLo qHi (2417205/8388608:ℚ) (1391629555699,1391629555720) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4922827/8388608:ℚ) (4296554132268,4296554132295) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (7019979/8388608:ℚ) (7540439717908,7540439717926) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw105,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (42517671/134217728:ℚ) (1617047070739,1617047070761) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (34129063/134217728:ℚ) (1141420726576,1141420726596) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (83311449/134217728:ℚ) (4696194032973,4696194033000) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (108477273/134217728:ℚ) (7135702514571,7135702514590) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw108,pw109,pw110,pw111]⟩

private def gap11Cap : ℚ := pw55.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt17 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def pw112 := cornerPower qLo qHi (154737/524288:ℚ) (1445467454993,1445467455015) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (336783/524288:ℚ) (4958369577335,4958369577362) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (402319/524288:ℚ) (6572495597071,6572495597092) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw112,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (43455063/134217728:ℚ) (1673916190673,1673916190696) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (35066455/134217728:ℚ) (1191507549519,1191507549539) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (90762665/134217728:ℚ) (5379113165575,5379113165600) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (99151273/134217728:ℚ) (6188124800927,6188124800950) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw115,pw116,pw117,pw118]⟩

private def gap12Cap : ℚ := pw72.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_leaf box_0110101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt20 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw119 := cornerPower qLo qHi (23180031/67108864:ℚ) (1854713787985,1854713788009) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (14791423/67108864:ℚ) (910006069595,910006069613) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (43928833/67108864:ℚ) (5108801167344,5108801167370) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (52317441/67108864:ℚ) (6739266418480,6739266418501) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw119,pw120,pw121,pw122]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw73.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw123 := cornerPower qLo qHi (13042515/33554432:ℚ) (2236400304446,2236400304472) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (4653907/33554432:ℚ) (436726604280,436726604292) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (20511917/33554432:ℚ) (4583786108287,4583786108314) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (28900525/33554432:ℚ) (7892678976070,7892678976086) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw123,pw124,pw125,pw126]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt32 pt27 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw127 := cornerPower qLo qHi (7973757/16777216:ℚ) (3075862580221,3075862580248) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (414851/16777216:ℚ) (28394764020,28394764025) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (8803459/16777216:ℚ) (3598363398260,3598363398288) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (17192067/16777216:ℚ) (10394739204488,10394739204494) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw127,pw128,pw129,pw130]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt33 pt25 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw131 := cornerPower qLo qHi (17915121/33554432:ℚ) (3698707079314,3698707079342) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (7250703/33554432:ℚ) (881888860220,881888860238) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (49193743/33554432:ℚ) (18338226462706,18338226462784) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw131,pw132,pw132,pw133]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt25 pt24 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw134 := cornerPower qLo qHi (2719689/4194304:ℚ) (5032735534521,5032735534548) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1474615/4194304:ℚ) (1907465673238,1907465673262) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (5668919/4194304:ℚ) (16120445647078,16120445647133) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw134,pw135,pw135,pw136]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw137 := cornerPower qLo qHi (3101151/16777216:ℚ) (688510038697,688510038713) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (11489759/16777216:ℚ) (5488048457262,5488048457287) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (22064673/16777216:ℚ) (15437431155054,15437431155102) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw137,pw138,pw139,pw137]⟩

private def pw140 := cornerPower qLo qHi (3003075/8388608:ℚ) (1962956296105,1962956296130) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (9579837/8388608:ℚ) (12342466729899,12342466729920) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1191229/8388608:ℚ) (453352253983,453352253995) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw140,pw140,pw141,pw142]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt37 pt7 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw143 := cornerPower qLo qHi (8169909/33554432:ℚ) (1065549724862,1065549724881) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (16558517/33554432:ℚ) (3264727245192,3264727245219) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (33773131/33554432:ℚ) (10103500457201,10103500457204) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8607307/33554432:ℚ) (1157372714519,1157372714539) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (2768727/8388608:ℚ) (1725772625840,1725772625863) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7717033/8388608:ℚ) (8761161449290,8761161449301) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3522729/8388608:ℚ) (2527954337930,2527954337957) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw147,pw147,pw148,pw149]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt39 pt11 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw150 := cornerPower qLo qHi (18307425/67108864:ℚ) (1275966425278,1275966425299) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (26696033/67108864:ℚ) (2319994518239,2319994518265) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (57190047/67108864:ℚ) (7760852010907,7760852010923) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (32024223/67108864:ℚ) (3095633304062,3095633304090) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (2651553/8388608:ℚ) (1611455287826,1611455287849) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6785631/8388608:ℚ) (7145382645583,7145382645602) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (4688479/8388608:ℚ) (3976918244945,3976918244972) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw154,pw154,pw155,pw156]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt41 pt15 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw157 := cornerPower qLo qHi (38582457/134217728:ℚ) (1386339506659,1386339506681) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (46971065/134217728:ℚ) (1893606039231,1893606039255) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (104023879/134217728:ℚ) (6676999768717,6676999768738) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (78858055/134217728:ℚ) (4304582180385,4304582180412) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (1296483/4194304:ℚ) (1555387454994,1555387455016) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3159965/4194304:ℚ) (6383885139464,6383885139486) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (2635677/4194304:ℚ) (4788568819911,4788568819938) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw161,pw161,pw162,pw163]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt43 pt19 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def pw164 := cornerPower qLo qHi (79132521/268435456:ℚ) (1442784150843,1442784150865) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (87521129/268435456:ℚ) (1692606517300,1692606517323) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (197691543/268435456:ℚ) (6157932140306,6157932140329) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (172525719/268435456:ℚ) (4962600759582,4962600759609) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (84942519/268435456:ℚ) (1614250285670,1614250285693) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (76553911/268435456:ℚ) (1368981334286,1368981334307) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (191881545/268435456:ℚ) (5873566533854,5873566533878) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (183492937/268435456:ℚ) (5471818218964,5471818218990) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw72,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap16Cap : ℚ := pw172.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw172 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_leaf box_10010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt45 pt20 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def pw173 := cornerPower qLo qHi (44392455/134217728:ℚ) (1731507502049,1731507502073) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (36003847/134217728:ℚ) (1242383809985,1242383810006) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (98213881/134217728:ℚ) (6095655651189,6095655651212) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (89825273/134217728:ℚ) (5291326628670,5291326628696) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw177.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw177 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_leaf box_10010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw178 := cornerPower qLo qHi (45329847/134217728:ℚ) (1789814635411,1789814635435) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (36941239/134217728:ℚ) (1294040910146,1294040910166) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (105665097/134217728:ℚ) (6844736711103,6844736711124) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (80499273/134217728:ℚ) (4447438126680,4447438126707) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw178,pw179,pw180,pw181]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt42 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw182 := cornerPower qLo qHi (24117423/67108864:ℚ) (1974990553396,1974990553421) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (15728815/67108864:ℚ) (1003091784048,1003091784067) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (51380049/67108864:ℚ) (6548887544423,6548887544445) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (42991441/67108864:ℚ) (4937096368515,4937096368542) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw182,pw183,pw184,pw185]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw186 := cornerPower qLo qHi (25054815/67108864:ℚ) (2098033781685,2098033781710) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (16666207/67108864:ℚ) (1099481298348,1099481298367) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (58831265/67108864:ℚ) (8116802871292,8116802871306) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (33665441/67108864:ℚ) (3350828813808,3350828813836) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw186,pw187,pw188,pw189]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt40 pt42 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw190 := cornerPower qLo qHi (53014629/134217728:ℚ) (2294054281325,2294054281351) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (27848805/134217728:ℚ) (826923533940,826923533957) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (114757531/134217728:ℚ) (7801481483020,7801481483036) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (72814491/134217728:ℚ) (3793556324268,3793556324296) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw190,pw191,pw192,pw193]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw194 := cornerPower qLo qHi (13979907/33554432:ℚ) (2496462048356,2496462048383) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (5591299/33554432:ℚ) (584148494696,584148494710) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (27963133/33554432:ℚ) (7490795282232,7490795282249) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (19574525/33554432:ℚ) (4256236990727,4256236990755) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw194,pw195,pw196,pw197]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt51 pt49 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw198 := cornerPower qLo qHi (14917299/33554432:ℚ) (2766932614185,2766932614212) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (6528691/33554432:ℚ) (746814036229,746814036245) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (35414349/33554432:ℚ) (10892678232071,10892678232080) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (10248525/33554432:ℚ) (1526173824125,1526173824148) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw198,pw199,pw200,pw201]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt38 pt40 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw202 := cornerPower qLo qHi (32739597/67108864:ℚ) (3205950365659,3205950365687) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (7573773/67108864:ℚ) (314991894698,314991894708) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (67923699/67108864:ℚ) (10193128242491,10193128242496) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (25980659/67108864:ℚ) (2222234272521,2222234272546) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw202,pw203,pw204,pw205]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def pw206 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (14448603/33554432:ℚ) (2630414131419,2630414131445) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (6059995/33554432:ℚ) (663640429223,663640429238) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (31688741/33554432:ℚ) (9133174482280,9133174482289) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (14911525/33554432:ℚ) (2765235328350,2765235328377) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw38,pw206,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (31802205/67108864:ℚ) (3061686748282,3061686748310) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (6636381/67108864:ℚ) (255477517919,255477517928) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (60472483/67108864:ℚ) (8478610590160,8478610590172) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (35306659/67108864:ℚ) (3613408698355,3613408698382) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw206,![pw211,pw212,pw213,pw214]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_leaf box_10011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt55 pt52 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw215 := cornerPower qLo qHi (8911149/16777216:ℚ) (3668378946561,3668378946589) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (522541/16777216:ℚ) (40935137266,40935137271) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (16254675/16777216:ℚ) (9510866171913,9510866171919) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (7866067/16777216:ℚ) (3010281864178,3010281864205) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw219.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw219 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt54 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw220 := cornerPower qLo qHi (3471771/8388608:ℚ) (2470240986215,2470240986241) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (13305445/8388608:ℚ) (20774501002911,20774501003016) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw220,pw220,pw221,pw220]⟩

private def pw222 := cornerPower qLo qHi (9848541/16777216:ℚ) (4298551135359,4298551135386) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1459933/16777216:ℚ) (208605817378,208605817387) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (23705891/16777216:ℚ) (17296592102474,17296592102541) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw222,pw223,pw224,pw223]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt58 pt38 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw225 := cornerPower qLo qHi (22602081/33554432:ℚ) (5345866554332,5345866554358) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (2563743/33554432:ℚ) (169743974436,169743974443) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (44506783/33554432:ℚ) (15647225991324,15647225991374) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw225,pw226,pw227,pw226]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt59 pt53 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw228 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (9379845/16777216:ℚ) (3978859084222,3978859084249) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (991237/16777216:ℚ) (112929233191,112929233198) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (19980283/16777216:ℚ) (13190756741260,13190756741287) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3203067/16777216:ℚ) (724716383279,724716383295) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw228,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (21664689/33554432:ℚ) (4998747433649,4998747433675) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (3501135/33554432:ℚ) (278159737137,278159737146) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (37055567/33554432:ℚ) (11703548096237,11703548096252) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (11889743/33554432:ℚ) (1931308619890,1931308619914) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw228,![pw233,pw234,pw235,pw236]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt61 pt57 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw237 := cornerPower qLo qHi (3188385/4194304:ℚ) (6475125156921,6475125156943) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1005919/4194304:ℚ) (1040326538154,1040326538173) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (5200223/4194304:ℚ) (14059677828601,14059677828637) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw237,pw238,pw239,pw238]⟩

private def pw240 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw240.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw240 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt60 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def pw241 := cornerPower qLo qHi (90752517/268435456:ℚ) (1792719985117,1792719985141) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (65586693/268435456:ℚ) (1071432166371,1071432166390) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (186071547/268435456:ℚ) (5594193839894,5594193839918) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (194460155/268435456:ℚ) (5999161968397,5999161968421) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw241,pw242,pw243,pw244]⟩

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt46 pt31 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw245 := cornerPower qLo qHi (23648727/67108864:ℚ) (1914503553734,1914503553758) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (15260119/67108864:ℚ) (956130787477,956130787495) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (47654441/67108864:ℚ) (5812370775516,5812370775540) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw245,pw246,pw247,pw247]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw248 := cornerPower qLo qHi (50202453/134217728:ℚ) (2104196907676,2104196907701) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (25036629/134217728:ℚ) (698540208860,698540208876) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (92403883/134217728:ℚ) (5534092527605,5534092527630) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (100792491/134217728:ℚ) (6351256652131,6351256652154) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw248,pw249,pw250,pw251]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt65 pt32 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw252 := cornerPower qLo qHi (51139845/134217728:ℚ) (2166809396974,2166809397000) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (25974021/134217728:ℚ) (740444812105,740444812121) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (99855099/134217728:ℚ) (6257890977760,6257890977783) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (91466491/134217728:ℚ) (5445376087411,5445376087436) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw252,pw253,pw254,pw255]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt49 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw256 := cornerPower qLo qHi (13511211/33554432:ℚ) (2365111740755,2365111740781) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (5122603/33554432:ℚ) (508463508273,508463508287) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (24237525/33554432:ℚ) (5971805123326,5971805123350) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw256,pw257,pw258,pw258]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw259 := cornerPower qLo qHi (56012451/134217728:ℚ) (2503033268807,2503033268834) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (14069411/134217728:ℚ) (280204686777,280204686787) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (86593885/134217728:ℚ) (4992817863368,4992817863394) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (111759709/134217728:ℚ) (7480944941275,7480944941293) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw13,pw55,![pw259,pw260,pw261,pw262]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt66 pt33 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw263 := cornerPower qLo qHi (29927421/67108864:ℚ) (2780589379156,2780589379183) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (4761597/67108864:ℚ) (150950617618,150950617625) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (45570051/67108864:ℚ) (5414610399016,5414610399041) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (53958659/67108864:ℚ) (7077409912326,7077409912345) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw263,pw264,pw265,pw266]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt68 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw267 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (52077237/134217728:ℚ) (2230096878141,2230096878166) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (26911413/134217728:ℚ) (783243608865,783243608882) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (107306315/134217728:ℚ) (7014004664536,7014004664555) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (82140491/134217728:ℚ) (4592008087094,4592008087121) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw15,pw267,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (13745559/33554432:ℚ) (2430459396097,2430459396123) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (5356951/33554432:ℚ) (545821722426,545821722440) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (26100329/33554432:ℚ) (6715438778469,6715438778490) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (21906025/33554432:ℚ) (5087291682346,5087291682372) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw55,pw267,![pw272,pw273,pw274,pw275]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt71 pt67 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw276 := cornerPower qLo qHi (58824627/134217728:ℚ) (2705117121892,2705117121919) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (16881587/134217728:ℚ) (374028878209,374028878221) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (108947533/134217728:ℚ) (7184793865972,7184793865991) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (83781709/134217728:ℚ) (4738277762489,4738277762516) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw280.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw280 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt52 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw281 := cornerPower qLo qHi (30864813/67108864:ℚ) (2919889478382,2919889478409) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (5698989/67108864:ℚ) (200693627304,200693627313) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (53021267/67108864:ℚ) (6883528688806,6883528688826) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (44632659/67108864:ℚ) (5239141723797,5239141723822) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw281,pw282,pw283,pw284]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt73 pt68 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw285 := cornerPower qLo qHi (8442453/16777216:ℚ) (3367308928297,3367308928325) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (53845/16777216:ℚ) (1116292228,1116292231) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (12529067/16777216:ℚ) (6295422901151,6295422901174) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw285,pw286,pw287,pw287]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt74 pt70 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw288 := cornerPower qLo qHi (35737419/67108864:ℚ) (3683531493099,3683531493127) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (6205621/67108864:ℚ) (229698030258,229698030267) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (39760053/67108864:ℚ) (4362001660931,4362001660959) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (64925877/67108864:ℚ) (9489354460419,9489354460426) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw288,pw289,pw290,pw291]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt70 pt34 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw292 := cornerPower qLo qHi (19789905/33554432:ℚ) (4330701995369,4330701995396) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5375919/33554432:ℚ) (548888081340,548888081354) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (22153135/33554432:ℚ) (5178547523194,5178547523219) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (30541743/33554432:ℚ) (8614789221366,8614789221378) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw292,pw293,pw294,pw295]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def pw296 := cornerPower qLo qHi (8676801/16777216:ℚ) (3516654708442,3516654708470) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (288193/16777216:ℚ) (15939819005,15939819009) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (14391871/16777216:ℚ) (7842189199103,7842189199119) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (10197567/16777216:ℚ) (4542491595870,4542491595897) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw38,pw206,![pw296,pw297,pw298,pw299]⟩

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_leaf box_11001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt56 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw300 := cornerPower qLo qHi (38549595/67108864:ℚ) (4153405381716,4153405381743) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (3393445/67108864:ℚ) (88240543461,88240543467) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (62113701/67108864:ℚ) (8846208652239,8846208652249) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (36947877/67108864:ℚ) (3883228429314,3883228429342) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw300,pw301,pw302,pw303]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw304 := cornerPower qLo qHi (37612203/67108864:ℚ) (3994472270144,3994472270172) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (4330837/67108864:ℚ) (129886757324,129886757331) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (54662485/67108864:ℚ) (7224285035856,7224285035875) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (46273877/67108864:ℚ) (5547755529639,5547755529664) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw13,pw206,![pw304,pw305,pw306,pw307]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt78 pt75 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw308 := cornerPower qLo qHi (20727297/33554432:ℚ) (4660305632498,4660305632525) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (4438527/33554432:ℚ) (405128660498,405128660510) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (29604351/33554432:ℚ) (8199493009518,8199493009532) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (21215743/33554432:ℚ) (4835564797638,4835564797665) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw308,pw309,pw310,pw311]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw312 := cornerPower qLo qHi (2954037/4194304:ℚ) (5737187061385,5737187061409) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1240267/4194304:ℚ) (1449857994247,1449857994269) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (3337419/4194304:ℚ) (6961355079061,6961355079081) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw312,pw313,pw314,pw314]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw315 := cornerPower qLo qHi (18852513/33554432:ℚ) (4010108011969,4010108011997) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (6313311/33554432:ℚ) (708143483988,708143484004) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (14701919/33554432:ℚ) (2703881730416,2703881730443) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (39867743/33554432:ℚ) (13142225944669,13142225944696) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw228,pw15,![pw315,pw316,pw317,pw318]⟩

private def pw319 := cornerPower qLo qHi (2836863/4194304:ℚ) (5380705526379,5380705526405) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (1357441/4194304:ℚ) (1672881386702,1672881386725) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (2406017/4194304:ℚ) (4144303267163,4144303267190) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (4503169/4194304:ℚ) (11192041552384,11192041552395) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw228,pw13,![pw319,pw320,pw321,pw322]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt77 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def pw323 := cornerPower qLo qHi (25599903/33554432:ℚ) (6512512429759,6512512429781) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (16343137/33554432:ℚ) (3197678374655,3197678374683) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (41508961/33554432:ℚ) (14009989497613,14009989497648) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw323,pw324,pw324,pw325]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt84 pt36 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw326 := cornerPower qLo qHi (43422201/67108864:ℚ) (5015730858842,5015730858868) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (15298055/67108864:ℚ) (959900823163,959900823181) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (48852487/67108864:ℚ) (6045669947420,6045669947443) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (57241095/67108864:ℚ) (7771834480868,7771834480885) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw206,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (49232199/67108864:ℚ) (6120317606848,6120317606872) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (26265273/67108864:ℚ) (2260942396831,2260942396857) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (43042489/67108864:ℚ) (4946391126827,4946391126853) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (68208313/67108864:ℚ) (10260906910269,10260906910274) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw228,pw206,![pw330,pw331,pw332,pw333]⟩

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_leaf box_1101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt86 pt84 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half true true

private def pw334 := cornerPower qLo qHi (26537295/33554432:ℚ) (6894504137941,6894504137961) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (15405745/33554432:ℚ) (2911898190557,2911898190585) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (23794353/33554432:ℚ) (5799668243325,5799668243349) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (32182961/33554432:ℚ) (9359966832378,9359966832385) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw228,pw3,![pw334,pw335,pw336,pw337]⟩

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_leaf box_1101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt82 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half true false

private def pw338 := cornerPower qLo qHi (55042197/67108864:ℚ) (7303985240990,7303985241008) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (37232491/67108864:ℚ) (3930746088163,3930746088191) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (79175531/67108864:ℚ) (12996245199815,12996245199841) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw206,![pw338,pw339,pw339,pw340]⟩

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_leaf box_1101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt87 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half true true

private def pw341 := cornerPower qLo qHi (14721147/16777216:ℚ) (8128466279585,8128466279600) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (10444677/16777216:ℚ) (4718188421140,4718188421167) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (18833285/16777216:ℚ) (12010882454381,12010882454398) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw341,pw342,pw342,pw343]⟩

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_leaf box_1101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 true check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw344 := cornerPower qLo qHi (46234377/67108864:ℚ) (5540251594710,5540251594735) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (12485879/67108864:ℚ) (695673683588,695673683603) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (71206135/67108864:ℚ) (10984821740516,10984821740526) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (29263095/67108864:ℚ) (2683397453722,2683397453749) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw38,pw228,![pw344,pw345,pw346,pw347]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt62 pt79 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw348 := cornerPower qLo qHi (3071211/4194304:ℚ) (6102038301050,6102038301074) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1123093/4194304:ℚ) (1238837738591,1238837738611) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (4268821/4194304:ℚ) (10283047838640,10283047838645) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (2171669/4194304:ℚ) (3523000279385,3523000279413) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw228,![pw348,pw349,pw350,pw351]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt91 pt81 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw352 := cornerPower qLo qHi (53919159/67108864:ℚ) (7069200042261,7069200042281) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (21578313/67108864:ℚ) (1655732128161,1655732128185) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (80298569/67108864:ℚ) (13289628127739,13289628127767) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw352,pw353,pw354,pw353]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt91 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw355 := cornerPower qLo qHi (28412079/33554432:ℚ) (7682302561474,7682302561491) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (13530961/33554432:ℚ) (2370593615117,2370593615143) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (38696785/33554432:ℚ) (12535705814969,12535705814991) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw355,pw356,pw357,pw356]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt93 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw358 := cornerPower qLo qHi (44359593/67108864:ℚ) (5188429166291,5188429166317) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (14360663/67108864:ℚ) (868361492263,868361492280) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (56303703/67108864:ℚ) (7571079685270,7571079685288) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (47915095/67108864:ℚ) (5862840044133,5862840044157) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw206,pw3,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (52044375/67108864:ℚ) (6683600576719,6683600576740) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (23453097/67108864:ℚ) (1889462673130,1889462673155) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (65396137/67108864:ℚ) (9598522124148,9598522124153) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (40230313/67108864:ℚ) (4444054427514,4444054427541) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw206,pw228,![pw362,pw363,pw364,pw365]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw366 := cornerPower qLo qHi (27474687/33554432:ℚ) (7284472224815,7284472224833) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (14468353/33554432:ℚ) (2636115221777,2636115221803) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (31245569/33554432:ℚ) (8931558699283,8931558699293) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (22856961/33554432:ℚ) (5441729833035,5441729833061) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw228,![pw366,pw367,pw368,pw369]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt96 pt82 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw370 := cornerPower qLo qHi (59729157/67108864:ℚ) (8314022520899,8314022520912) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (32545531/67108864:ℚ) (3175882839249,3175882839277) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (74488571/67108864:ℚ) (11798159507878,11798159507894) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw206,pw0,![pw370,pw371,pw372,pw371]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt94 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half false true

private def pw373 := cornerPower qLo qHi (15658539/16777216:ℚ) (8963978402330,8963978402340) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (9507285/16777216:ℚ) (4064880546953,4064880546981) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (17895893/16777216:ℚ) (11077251399617,11077251399628) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw373,pw374,pw375,pw374]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw376 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (51106983/67108864:ℚ) (6493808862927,6493808862949) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (24390489/67108864:ℚ) (2010549945580,2010549945604) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (57944921/67108864:ℚ) (7923838937435,7923838937451) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (49556313/67108864:ℚ) (6184302313798,6184302313821) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw376,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (56916981/67108864:ℚ) (7702201980066,7702201980082) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (35357707/67108864:ℚ) (3621692730318,3621692730346) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (52134923/67108864:ℚ) (6702040343851,6702040343872) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (60523531/67108864:ℚ) (8489957348678,8489957348690) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw228,pw376,![pw381,pw382,pw383,pw384]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_leaf box_1111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt100 pt88 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw385 := cornerPower qLo qHi (15189843/16777216:ℚ) (8542451868888,8542451868900) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (9975981/16777216:ℚ) (4387044887547,4387044887574) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (14170285/16777216:ℚ) (7651679531252,7651679531269) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw228,pw228,![pw385,pw386,pw387,pw387]⟩

private def pw388 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw388.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw388 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_leaf box_1111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt97 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw389 := cornerPower qLo qHi (62726979/67108864:ℚ) (8985042959372,8985042959381) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (46324925/67108864:ℚ) (5557458824625,5557458824650) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (71490749/67108864:ℚ) (11054493694492,11054493694503) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw0,pw376,![pw389,pw390,pw390,pw391]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt101 pt90 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw392 := cornerPower qLo qHi (33284685/33554432:ℚ) (9872883411082,9872883411085) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (25435571/33554432:ℚ) (6446376952365,6446376952387) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (33824179/33554432:ℚ) (10127715775187,10127715775191) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw0,pw228,![pw392,pw393,pw393,pw394]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw395 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (58791765/67108864:ℚ) (8108166971426,8108166971441) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (33482923/67108864:ℚ) (3322081127118,3322081127146) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (67037355/67108864:ℚ) (9983116424801,9983116424804) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (41871531/67108864:ℚ) (4734814004995,4734814005021) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw3,pw395,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (64601763/67108864:ℚ) (9414382197855,9414382197862) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (44450141/67108864:ℚ) (5205225145376,5205225145401) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (61227357/67108864:ℚ) (8646971150553,8646971150564) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (52838749/67108864:ℚ) (6846009967297,6846009967317) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw228,pw395,![pw400,pw401,pw402,pw403]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw240.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw240 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_leaf box_1111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt105 pt102 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw404 := cornerPower qLo qHi (34222077/33554432:ℚ) (10317196166343,10317196166348) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (24498179/33554432:ℚ) (6073913789891,6073913789915) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (32886787/33554432:ℚ) (9686474516413,9686474516418) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw228,pw0,![pw404,pw405,pw406,pw405]⟩

private def pw407 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw407.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw407 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_leaf box_1111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt99 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half false false

private def pw408 := cornerPower qLo qHi (63664371/67108864:ℚ) (9198788089450,9198788089458) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (45387533/67108864:ℚ) (5380278086631,5380278086657) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (53776141/67108864:ℚ) (7039503924509,7039503924529) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (62164749/67108864:ℚ) (8857734473060,8857734473071) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw395,pw228,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (71349153/67108864:ℚ) (11019811444889,11019811444899) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (54479967/67108864:ℚ) (7186090110897,7186090110916) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (62868575/67108864:ℚ) (9017210829912,9017210829921) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw395,pw0,![pw412,pw413,pw414,pw413]⟩

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_leaf box_1111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw415 := cornerPower qLo qHi (9281769/8388608:ℚ) (11739365060138,11739365060154) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (7495447/8388608:ℚ) (8365799246633,8365799246646) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw415,pw416,pw416,pw416]⟩

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_leaf box_1111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt104 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(23/50:ℚ), (13/50:ℚ), (4/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (6/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (4/25:ℚ), (1/5:ℚ)], ![(19/50:ℚ), (13/50:ℚ), (6/25:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (13/50:ℚ), (4/25:ℚ), (1/5:ℚ)], ![(19/50:ℚ), (9/50:ℚ), (6/25:ℚ), (1/5:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(67563823/250000000:ℚ), (69696627/200000000:ℚ), (381261573/1000000000:ℚ)], ![(331332509/1000000000:ℚ), (289037063/1000000000:ℚ), (94907607/250000000:ℚ)], ![(328487623/1000000000:ℚ), (345879547/1000000000:ℚ), (32563283/100000000:ℚ)], ![(313592571/1000000000:ℚ), (162419981/500000000:ℚ), (361567467/1000000000:ℚ)], ![(39761161/125000000:ℚ), (86642919/250000000:ℚ), (83834759/250000000:ℚ)], ![(340913947/1000000000:ℚ), (326803641/1000000000:ℚ), (83070603/250000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHigherCornerChart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
      let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let centralW : Fin 6 → Fin 4 → ℚ := ![![7/20, 27/80, 3/16, 1/8], ![7/20, 21/80, 21/80, 1/8], ![7/20, 21/80, 3/16, 1/5], ![11/40, 27/80, 21/80, 1/8], ![11/40, 27/80, 3/16, 1/5], ![11/40, 21/80, 21/80, 1/5]]
      let centralA : Fin 6 → Fin 3 → ℚ := ![![292143257/1000000000, 44136353/125000000, 354765919/1000000000], ![327922867/1000000000, 327922867/1000000000, 172077133/500000000], ![320111897/1000000000, 335847377/1000000000, 172020363/500000000], ![163156769/500000000, 170565973/500000000, 83138629/250000000], ![39578947/125000000, 346081941/1000000000, 337286483/1000000000], ![335014151/1000000000, 66343351/200000000, 166634547/500000000]]
      let higherW : Fin 6 → Fin 4 → ℚ := ![![23/50, 13/50, 4/25, 3/25], ![23/50, 9/50, 6/25, 3/25], ![23/50, 9/50, 4/25, 1/5], ![19/50, 13/50, 6/25, 3/25], ![19/50, 13/50, 4/25, 1/5], ![19/50, 9/50, 6/25, 1/5]]
      let higherA : Fin 6 → Fin 3 → ℚ := ![![67563823/250000000, 69696627/200000000, 381261573/1000000000], ![331332509/1000000000, 289037063/1000000000, 94907607/250000000], ![328487623/1000000000, 345879547/1000000000, 32563283/100000000], ![313592571/1000000000, 162419981/500000000, 361567467/1000000000], ![39761161/125000000, 86642919/250000000, 83834759/250000000], ![340913947/1000000000, 326803641/1000000000, 83070603/250000000]]
      (∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(centralW j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(centralA j k:ℝ)*|z k|^q) ∧
      (∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(higherW j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(higherA j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨⟨cornerShift 0 HlawkaCentralCornerChart0.center x y, ?_⟩,
    ⟨cornerShift 0 HlawkaHigherCornerChart0.center x y, ?_⟩⟩
  · intro j
    have H := HlawkaCentralCornerChart0.verified x y hx hy j
    fin_cases j <;> exact H
  · intro j
    have H := HlawkaHigherCornerChart0.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

