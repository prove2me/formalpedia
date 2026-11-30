-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_101_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:46.146054+00:00
-- url     : https://prove2.me/submissions/e40ebb16-597a-40a5-aa29-34a0e13640ef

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

namespace HlawkaCompactBox101Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(3368685/4194304:ℚ), (176965/1048576:ℚ), (-10561/262144:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)] ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)] ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)],
  cornerProfileOf 2 ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)],
  cornerProfileOf 2 ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)] ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)] ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (51217/8388608:ℚ) (3093541509,3093541512) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (16828433/8388608:ℚ) (30145285382696,30145285382923) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1794439/8388608:ℚ) (867867874203,867867874221) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2399865/8388608:ℚ) (1375840172320,1375840172342) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (14377351/8388608:ℚ) (23488957995830,23488957995968) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (219209/2097152:ℚ) (278941997299,278941997309) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1877943/2097152:ℚ) (8394696633079,8394696633092) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2316361/2097152:ℚ) (11706656418332,11706656418347) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1310029/4194304:ℚ) (1581223442684,1581223442707) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (787123/4194304:ℚ) (705243065099,705243065115) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2884275/4194304:ℚ) (5523931246510,5523931246535) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (3407181/4194304:ℚ) (7193393801890,7193393801909) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw17 := cornerPower qLo qHi (3537661/8388608:ℚ) (2544958871928,2544958871954) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4850947/8388608:ℚ) (4197546127014,4197546127042) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (11926269/8388608:ℚ) (17466487194132,17466487194200) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (4414497/16777216:ℚ) (1204973377310,1204973377330) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3974111/16777216:ℚ) (1020088400242,1020088400261) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (21191713/16777216:ℚ) (14480660503243,14480660503282) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (7900941/16777216:ℚ) (3031462194039,3031462194066) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (8876275/16777216:ℚ) (3645650823119,3645650823146) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (487667/16777216:ℚ) (36690372830,36690372835) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16289549/16777216:ℚ) (9543228137621,9543228137627) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw23,pw24,pw25,pw26]⟩

private def gap2Cap : ℚ := pw15.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw27 := cornerPower qLo qHi (6157719/16777216:ℚ) (2042047202999,2042047203024) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6425193/16777216:ℚ) (2184410157354,2184410157380) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2230889/16777216:ℚ) (408497490866,408497490878) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (18740631/16777216:ℚ) (11917362085350,11917362085367) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (3491669/8388608:ℚ) (2492718253044,2492718253071) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (2799787/8388608:ℚ) (1756557991614,1756557991638) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (4896939/8388608:ℚ) (4260797696683,4260797696710) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (5588821/8388608:ℚ) (5253643981682,5253643981707) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw36.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw37 := cornerPower qLo qHi (13141057/33554432:ℚ) (2263240533629,2263240533655) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (12024767/33554432:ℚ) (1966186256550,1966186256574) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (29918273/33554432:ℚ) (8337727078971,8337727078984) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw37,pw38,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (16627501/33554432:ℚ) (3286310721291,3286310721319) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16926931/33554432:ℚ) (3380602049155,3380602049183) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (8538323/33554432:ℚ) (1142705320990,1142705321010) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (25016109/33554432:ℚ) (6278696990832,6278696990854) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw40,pw41,pw42,pw43]⟩

private def gap4Cap : ℚ := pw35.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw44 := cornerPower qLo qHi (14884279/33554432:ℚ) (2757231466843,2757231466870) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (14475849/33554432:ℚ) (2638280230560,2638280230586) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (10281545/33554432:ℚ) (1533974775668,1533974775691) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (27467191/33554432:ℚ) (7281322451866,7281322451884) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (7854949/16777216:ℚ) (3003541000041,3003541000068) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (6825115/16777216:ℚ) (2403797728374,2403797728400) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (8922267/16777216:ℚ) (3675635736840,3675635736868) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (9952101/16777216:ℚ) (4370412082004,4370412082031) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw53.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def pw54 := cornerPower qLo qHi (272705/524288:ℚ) (3548672249951,3548672249979) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (251583/524288:ℚ) (3123010797732,3123010797759) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw54,pw55,pw55,pw54]⟩

private def gap6Cap : ℚ := pw52.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_leaf box_0011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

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

private def pw56 := cornerPower qLo qHi (1702455/8388608:ℚ) (798421773674,798421773690) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (15074761/8388608:ℚ) (25320303229698,25320303229859) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw56,pw56,pw57,pw56]⟩

private def pw58 := cornerPower qLo qHi (3445677/8388608:ℚ) (2440878613833,2440878613860) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (748627/8388608:ℚ) (217120913014,217120913022) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (13331539/8388608:ℚ) (20839112502215,20839112502320) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw58,pw59,pw60,pw59]⟩

private def gap7Cap : ℚ := pw3.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_leaf box_010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw61 := cornerPower qLo qHi (6065735/16777216:ℚ) (1993911024710,1993911024735) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (2322873/16777216:ℚ) (435513406906,435513406918) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (19100089/16777216:ℚ) (12281684811379,12281684811399) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw61,pw62,pw63,pw61]⟩

private def pw64 := cornerPower qLo qHi (7808957/16777216:ℚ) (2975715274338,2975715274365) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (4773955/16777216:ℚ) (1364148256666,1364148256687) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (17356867/16777216:ℚ) (10553110333282,10553110333289) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (3614653/16777216:ℚ) (877767596028,877767596046) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw64,pw65,pw66,pw67]⟩

private def gap8Cap : ℚ := pw15.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw68 := cornerPower qLo qHi (14792295/33554432:ℚ) (2730273301794,2730273301821) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (10373529/33554432:ℚ) (1555783218184,1555783218206) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (27150745/33554432:ℚ) (7148813145158,7148813145177) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw68,pw69,pw70,pw68]⟩

private def pw71 := cornerPower qLo qHi (16535517/33554432:ℚ) (3257542757809,3257542757836) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (12824611/33554432:ℚ) (2177469817231,2177469817256) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (25407523/33554432:ℚ) (6435113929056,6435113929079) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (12341213/33554432:ℚ) (2048825167166,2048825167191) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw71,pw72,pw73,pw74]⟩

private def gap9Cap : ℚ := pw35.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt12 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def pw75 := cornerPower qLo qHi (18278739/33554432:ℚ) (3818397099149,3818397099177) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (15275693/33554432:ℚ) (2873033552962,2873033552989) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (23664301/33554432:ℚ) (5749506810834,5749506810858) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (9890131/33554432:ℚ) (1442452620007,1442452620028) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw75,pw76,pw77,pw78]⟩

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_leaf box_0110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt13 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw79 := cornerPower qLo qHi (9552179/16777216:ℚ) (4095345293868,4095345293896) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7225037/16777216:ℚ) (2630838597378,2630838597404) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (15613645/16777216:ℚ) (8923278592814,8923278592824) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1163571/16777216:ℚ) (145594226137,145594226144) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw79,pw80,pw81,pw82]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw36.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw83 := cornerPower qLo qHi (539661/1048576:ℚ) (3489569028951,3489569028979) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (246771/1048576:ℚ) (1009622173955,1009622173973) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1557491/1048576:ℚ) (18721350929023,18721350929105) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw83,pw84,pw85,pw84]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt15 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw86 := cornerPower qLo qHi (5188899/8388608:ℚ) (4670394331550,4670394331576) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3199709/8388608:ℚ) (2170537631812,2170537631837) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (11588317/8388608:ℚ) (16688547042564,16688547042624) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw86,pw87,pw88,pw87]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw89 := cornerPower qLo qHi (551159/1048576:ℚ) (3608141026764,3608141026792) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (759561/1048576:ℚ) (5998548865084,5998548865108) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1337591/1048576:ℚ) (14708475571818,14708475571859) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw89,pw90,pw89,pw91]⟩

private def pw92 := cornerPower qLo qHi (9644163/16777216:ℚ) (4158026768002,4158026768029) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (11327357/16777216:ℚ) (5365610884415,5365610884441) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1255555/16777216:ℚ) (164253955042,164253955050) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (13838467/16777216:ℚ) (7369644747057,7369644747075) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw92,pw93,pw94,pw95]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt24 pt6 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw96 := cornerPower qLo qHi (5280883/8388608:ℚ) (4802295938014,4802295938040) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (7302029/8388608:ℚ) (8026233672049,8026233672064) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (9475187/8388608:ℚ) (12129451753187,12129451753206) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw96,pw97,pw96,pw98]⟩

private def pw99 := cornerPower qLo qHi (11387385/16777216:ℚ) (5410748184921,5410748184947) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (13778439/16777216:ℚ) (7319041339908,7319041339927) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2998777/16777216:ℚ) (652835131528,652835131542) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw99,pw100,pw101,pw99]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw102 := cornerPower qLo qHi (20113945/33554432:ℚ) (4443630207931,4443630207958) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (21829095/33554432:ℚ) (5059004398031,5059004398057) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (5051879/33554432:ℚ) (497382117904,497382117917) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw102,pw103,pw104,pw102]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt25 pt10 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw105 := cornerPower qLo qHi (18370723/33554432:ℚ) (3848897422684,3848897422712) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (19378013/33554432:ℚ) (4188712118223,4188712118250) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (6795101/33554432:ℚ) (795688272183,795688272200) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (22565027/33554432:ℚ) (5331982527776,5331982527802) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (34080621/67108864:ℚ) (3416561956165,3416561956192) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (33028243/67108864:ℚ) (3250864712500,3250864712527) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (24639635/67108864:ℚ) (2043198280600,2043198280625) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (42469229/67108864:ℚ) (4842383901941,4842383901967) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (37567065/67108864:ℚ) (3986877065990,3986877066018) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (37930407/67108864:ℚ) (4048166462921,4048166462949) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (21153191/67108864:ℚ) (1604329125622,1604329125645) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw113,pw114,pw115,pw113]⟩

private def gap12Cap : ℚ := pw52.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw116 := cornerPower qLo qHi (35823843/67108864:ℚ) (3697660171088,3697660171115) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (35479325/67108864:ℚ) (3641457003339,3641457003367) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (22896413/67108864:ℚ) (1818874774423,1818874774447) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (40018147/67108864:ℚ) (4406965024896,4406965024924) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw35,pw52,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (18324731/33554432:ℚ) (3833636066089,3833636066116) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (17326853/33554432:ℚ) (3508067129206,3508067129234) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (15229701/33554432:ℚ) (2859335517222,2859335517249) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (16227579/33554432:ℚ) (3161916653850,3161916653878) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw52,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap13Cap : ℚ := pw124.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_leaf box_100101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt32 pt13 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def pw125 := cornerPower qLo qHi (9598171/16777216:ℚ) (4126642106929,4126642106957) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (9276197/16777216:ℚ) (3909399086227,3909399086254) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7179045/16777216:ℚ) (2604344729580,2604344729606) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (7501019/16777216:ℚ) (2791886093867,2791886093894) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw129.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw129 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_leaf box_100101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt31 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw130 := cornerPower qLo qHi (41053509/67108864:ℚ) (4589042523718,4589042523745) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (42832571/67108864:ℚ) (4908210821534,4908210821561) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (17666747/67108864:ℚ) (1205920863201,1205920863221) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32664901/67108864:ℚ) (3194364998316,3194364998344) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw130,pw131,pw132,pw133]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw53.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt28 pt31 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw134 := cornerPower qLo qHi (75959749/134217728:ℚ) (4056537425708,4056537425735) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (75035195/134217728:ℚ) (3978559481744,3978559481772) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (49869371/134217728:ℚ) (2082112425006,2082112425031) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (67571141/134217728:ℚ) (3369799777599,3369799777627) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (82932637/134217728:ℚ) (4662394885230,4662394885257) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (84839523/134217728:ℚ) (4833447230508,4833447230535) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (42896483/134217728:ℚ) (1639941233679,1639941233702) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (57766813/134217728:ℚ) (2628423504141,2628423504168) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw138,pw139,pw140,pw141]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw129.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw129 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw142 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (79446193/134217728:ℚ) (4355577290122,4355577290149) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (79937359/134217728:ℚ) (4398333957441,4398333957468) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (46382927/134217728:ℚ) (1856163847172,1856163847197) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (62668977/134217728:ℚ) (2990626093590,2990626093617) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw52,pw142,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (20067953/33554432:ℚ) (4427536678341,4427536678368) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (19777935/33554432:ℚ) (4326551012997,4326551013025) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (13486479/33554432:ℚ) (2358253653871,2358253653897) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (13776497/33554432:ℚ) (2439135463276,2439135463302) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw7,pw142,![pw147,pw148,pw149,pw150]⟩

private def gap17Cap : ℚ := pw124.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw53.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_leaf box_1001011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt38 pt34 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def box_10010111110 : RayRectangle := box_1001011111.half false false

private def pw151 := cornerPower qLo qHi (159718005/268435456:ℚ) (4391502586306,4391502586333) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (159049099/268435456:ℚ) (4362387992458,4362387992485) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (100328843/268435456:ℚ) (2101670940880,2101670940905) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (117774965/268435456:ℚ) (2709699858046,2709699858073) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw124,pw142,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (166690893/268435456:ℚ) (4699231832762,4699231832788) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (168853427/268435456:ℚ) (4796224475317,4796224475343) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (93355955/268435456:ℚ) (1874912931520,1874912931544) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (107970637/268435456:ℚ) (2360984312891,2360984312917) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw124,pw15,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw160 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw160.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw161.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw161 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010111110 : CornerCheck form profiles criticalQ box_10010111110 :=
  cornerCheck_leaf box_10010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10010111111 : RayRectangle := box_1001011111.half false true

private def pw162 := cornerPower qLo qHi (5234891/8388608:ℚ) (4736175663634,4736175663661) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5250869/8388608:ℚ) (4759108033187,4759108033214) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (3153717/8388608:ℚ) (2121296865084,2121296865109) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3137739/8388608:ℚ) (2104287987327,2104287987352) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw162,pw163,pw164,pw165]⟩

private def gap21Cap : ℚ := pw159.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010111111 : CornerCheck form profiles criticalQ box_10010111111 :=
  cornerCheck_leaf box_10010111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_split box_1001011111 false check_10010111110 check_10010111111

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 true check_1001011110 check_1001011111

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

private def pw166 := cornerPower qLo qHi (23600389/33554432:ℚ) (5724914746462,5724914746486) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (26731259/33554432:ℚ) (6974545230330,6974545230350) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1565435/33554432:ℚ) (77666346381,77666346387) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (15211781/33554432:ℚ) (2854004854227,2854004854254) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw166,pw167,pw168,pw169]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt27 pt28 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw170 := cornerPower qLo qHi (48026397/67108864:ℚ) (5884439982835,5884439982859) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (52636899/67108864:ℚ) (6804605521588,6804605521609) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (10693859/67108864:ℚ) (544204211923,544204211936) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (22860573/67108864:ℚ) (1814364287551,1814364287575) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw170,pw171,pw172,pw173]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt43 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw174 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (44539953/67108864:ℚ) (5221904384663,5221904384688) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (47734735/67108864:ℚ) (5827900578186,5827900578211) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (14180303/67108864:ℚ) (851139466649,851139466666) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (27762737/67108864:ℚ) (2468629787167,2468629787194) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw35,pw174,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (89905525/134217728:ℚ) (5298821330123,5298821330148) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (94643851/134217728:ℚ) (5748221355941,5748221355965) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (35923595/134217728:ℚ) (1237997509097,1237997509117) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (47962485/134217728:ℚ) (1957344416681,1957344416705) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw52,pw174,![pw179,pw180,pw181,pw182]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw36.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt45 pt37 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half false false

private def pw183 := cornerPower qLo qHi (180636669/268435456:ℚ) (5337435263794,5337435263820) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (188462083/268435456:ℚ) (5708533738448,5708533738472) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (79410179/268435456:ℚ) (1450816097105,1450816097127) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (88361981/268435456:ℚ) (1718452835692,1718452835716) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw124,pw174,![pw183,pw184,pw185,pw186]⟩

private theorem check_1001111010 : CornerCheck form profiles criticalQ box_1001111010 :=
  cornerCheck_leaf box_1001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt46 pt41 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1001111011 : RayRectangle := box_100111101.half false true

private def box_10011110110 : RayRectangle := box_1001111011.half true false

private def box_100111101100 : RayRectangle := box_10011110110.half false false

private def pw187 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (173663781/268435456:ℚ) (5014585603130,5014585603156) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (178657755/268435456:ℚ) (5245055532602,5245055532628) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (86383067/268435456:ℚ) (1657855289757,1657855289780) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (98166309/268435456:ℚ) (2030325538277,2030325538302) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw124,pw187,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (334207405/536870912:ℚ) (4717690401501,4717690401528) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (336881235/536870912:ℚ) (4777652951623,4777652951650) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (194274899/536870912:ℚ) (1996702032721,1996702032746) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (208378285/536870912:ℚ) (2231273514107,2231273514132) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw159,pw15,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (348153181/536870912:ℚ) (5033491453195,5033491453222) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (356489891/536870912:ℚ) (5225859865995,5225859866021) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (180329123/536870912:ℚ) (1774346448102,1774346448126) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (188769629/536870912:ℚ) (1907768551700,1907768551725) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw159,pw187,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw201 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw201.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw201 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw36.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111101100 : CornerCheck form profiles criticalQ box_100111101100 :=
  cornerCheck_leaf box_100111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_100111101101 : RayRectangle := box_10011110110.half false true

private def box_1001111011010 : RayRectangle := box_100111101101.half true false

private def pw202 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (341180293/536870912:ℚ) (4874647026061,4874647026087) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (346685563/536870912:ℚ) (4999902622283,4999902622310) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (187302011/536870912:ℚ) (1884313530340,1884313530364) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (198573957/536870912:ℚ) (2067184675774,2067184675798) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw159,pw202,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (42750739/67108864:ℚ) (4893356650789,4893356650816) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (43232493/67108864:ℚ) (4981043487954,4981043487980) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (24358125/67108864:ℚ) (2006323191983,2006323192008) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (23876371/67108864:ℚ) (1943795147533,1943795147558) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw202,![pw207,pw208,pw209,pw210]⟩

private def gap25Cap : ℚ := pw200.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw200 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (9/32:ℚ) pw36.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111011010 : CornerCheck form profiles criticalQ box_1001111011010 :=
  cornerCheck_leaf box_1001111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt51 pt42 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1001111011011 : RayRectangle := box_100111101101.half true true

private def pw211 := cornerPower qLo qHi (21811175/33554432:ℚ) (5052423547567,5052423547593) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (22229017/33554432:ℚ) (5206690187205,5206690187231) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (11743257/33554432:ℚ) (1893731469924,1893731469948) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (11325415/33554432:ℚ) (1788050984409,1788050984433) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw7,pw187,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (9/32:ℚ) (5/16:ℚ) pw215.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw215 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111011011 : CornerCheck form profiles criticalQ box_1001111011011 :=
  cornerCheck_leaf box_1001111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt50 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_100111101101 : CornerCheck form profiles criticalQ box_100111101101 :=
  cornerCheck_split box_100111101101 true check_1001111011010 check_1001111011011

private theorem check_10011110110 : CornerCheck form profiles criticalQ box_10011110110 :=
  cornerCheck_split box_10011110110 false check_100111101100 check_100111101101

private def box_10011110111 : RayRectangle := box_1001111011.half true true

private def box_100111101110 : RayRectangle := box_10011110111.half false false

private def pw216 := cornerPower qLo qHi (362098957/536870912:ℚ) (5356781009580,5356781009606) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (376098547/536870912:ℚ) (5688728008472,5688728008497) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (166383347/536870912:ℚ) (1561832478649,1561832478671) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (169160973/536870912:ℚ) (1603359223285,1603359223308) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw159,pw174,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw220.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw220 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111101110 : CornerCheck form profiles criticalQ box_100111101110 :=
  cornerCheck_leaf box_100111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt47 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_100111101111 : RayRectangle := box_10011110111.half false true

private def box_1001111011110 : RayRectangle := box_100111101111.half true false

private def pw221 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (355126069/536870912:ℚ) (5194207896191,5194207896217) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (366294219/536870912:ℚ) (5455482009320,5455482009346) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (173356235/536870912:ℚ) (1666839228575,1666839228598) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (178965301/536870912:ℚ) (1753124439305,1753124439329) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw159,pw221,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (44493961/67108864:ℚ) (5213360620623,5213360620649) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (45683575/67108864:ℚ) (5436005315236,5436005315261) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (22614903/67108864:ℚ) (1783558007797,1783558007821) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (21425289/67108864:ℚ) (1637160562669,1637160562692) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw7,pw221,![pw226,pw227,pw228,pw229]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (11/32:ℚ) pw220.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw220 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111011110 : CornerCheck form profiles criticalQ box_1001111011110 :=
  cornerCheck_leaf box_1001111011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt55 pt53 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1001111011111 : RayRectangle := box_100111101111.half true true

private def pw230 := cornerPower qLo qHi (11341393/16777216:ℚ) (5376152575342,5376152575368) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (11727279/16777216:ℚ) (5668947695148,5668947695173) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (5435823/16777216:ℚ) (1675841074060,1675841074084) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (5049937/16777216:ℚ) (1491237324451,1491237324473) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw7,pw174,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def gap30Cap : ℚ := cornerSeparatedError qHi (11/32:ℚ) (3/8:ℚ) pw234.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((11/32:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw234 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111011111 : CornerCheck form profiles criticalQ box_1001111011111 :=
  cornerCheck_leaf box_1001111011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt54 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_100111101111 : CornerCheck form profiles criticalQ box_100111101111 :=
  cornerCheck_split box_100111101111 true check_1001111011110 check_1001111011111

private theorem check_10011110111 : CornerCheck form profiles criticalQ box_10011110111 :=
  cornerCheck_split box_10011110111 false check_100111101110 check_100111101111

private theorem check_1001111011 : CornerCheck form profiles criticalQ box_1001111011 :=
  cornerCheck_split box_1001111011 true check_10011110110 check_10011110111

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_split box_100111101 false check_1001111010 check_1001111011

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw235 := cornerPower qLo qHi (96878413/134217728:ℚ) (5964807946969,5964807946993) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (104448179/134217728:ℚ) (6720217090537,6720217090558) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (28950707/134217728:ℚ) (879379033023,879379033041) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (38158157/134217728:ℚ) (1362253186788,1362253186809) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw239.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw239 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt44 pt46 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def box_1001111110 : RayRectangle := box_100111111.half false false

private def pw240 := cornerPower qLo qHi (194582445/268435456:ℚ) (6005142637340,6005142637363) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (208070739/268435456:ℚ) (6678168784207,6678168784228) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (65464403/268435456:ℚ) (1068267543836,1068267543855) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (68753325/268435456:ℚ) (1154573270889,1154573270909) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw124,pw3,![pw240,pw241,pw242,pw243]⟩

private theorem check_1001111110 : CornerCheck form profiles criticalQ box_1001111110 :=
  cornerCheck_leaf box_1001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt58 pt47 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1001111111 : RayRectangle := box_100111111.half false true

private def box_10011111110 : RayRectangle := box_1001111111.half true false

private def box_100111111100 : RayRectangle := box_10011111110.half false false

private def pw244 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (187609557/268435456:ℚ) (5667659293522,5667659293547) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (198266411/268435456:ℚ) (6186337676970,6186337676993) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (72437291/268435456:ℚ) (1254152107674,1254152107694) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (78557653/268435456:ℚ) (1426207041607,1426207041629) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw124,pw244,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (376044733/536870912:ℚ) (5687437949380,5687437949404) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (395707203/536870912:ℚ) (6165934935769,6165934935792) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (152437571/536870912:ℚ) (1359494968749,1359494968771) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (149552317/536870912:ℚ) (1318937452182,1318937452203) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw159,pw244,![pw249,pw250,pw251,pw252]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw239.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw239 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111111100 : CornerCheck form profiles criticalQ box_100111111100 :=
  cornerCheck_leaf box_100111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt60 pt54 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_100111111101 : RayRectangle := box_10011111110.half false true

private def pw253 := cornerPower qLo qHi (23554397/33554432:ℚ) (5707242023398,5707242023423) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (24680099/33554432:ℚ) (6145557080705,6145557080728) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (10000035/33554432:ℚ) (1467940816222,1467940816244) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (8874333/33554432:ℚ) (1214795571156,1214795571176) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw7,pw244,![pw253,pw254,pw255,pw256]⟩

private theorem check_100111111101 : CornerCheck form profiles criticalQ box_100111111101 :=
  cornerCheck_leaf box_100111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt61 pt57 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_10011111110 : CornerCheck form profiles criticalQ box_10011111110 :=
  cornerCheck_split box_10011111110 false check_100111111100 check_100111111101

private def box_10011111111 : RayRectangle := box_1001111111.half true true

private def pw257 := cornerPower qLo qHi (3053251/4194304:ℚ) (6045577563491,6045577563514) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (3238205/4194304:ℚ) (6636217963839,6636217963861) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (1141053/4194304:ℚ) (1270383872420,1270383872440) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (956099/4194304:ℚ) (959853982166,959853982184) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw261.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw261 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111111 : CornerCheck form profiles criticalQ box_10011111111 :=
  cornerCheck_leaf box_10011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt59 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1001111111 : CornerCheck form profiles criticalQ box_1001111111 :=
  cornerCheck_split box_1001111111 true check_10011111110 check_10011111111

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_split box_100111111 false check_1001111110 check_1001111111

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_split box_10011111 false check_100111110 check_100111111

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

private def box_10100 : RayRectangle := box_1010.half true false

private def pw262 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (3076247/4194304:ℚ) (6117904692897,6117904692920) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (4263785/4194304:ℚ) (10263827159747,10263827159752) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (4124823/4194304:ℚ) (9738717121762,9738717121767) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw262,![pw263,pw264,pw263,pw265]⟩

private def pw266 := cornerPower qLo qHi (13130607/16777216:ℚ) (6781165893635,6781165893656) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (16229521/16777216:ℚ) (9487549252353,9487549252359) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (4741999/16777216:ℚ) (1349703748393,1349703748414) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (8936303/16777216:ℚ) (3684804681192,3684804681219) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw262,![pw266,pw267,pw268,pw269]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_leaf box_10100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt64 pt27 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_10101 : RayRectangle := box_1010.half true true

private def pw270 := cornerPower qLo qHi (7024105/8388608:ℚ) (7547465322764,7547465322782) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (9753111/8388608:ℚ) (12698165211200,12698165211224) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw270,pw271,pw270,pw270]⟩

private def pw272 := cornerPower qLo qHi (14873829/16777216:ℚ) (8262491753561,8262491753574) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (18680603/16777216:ℚ) (11856916922414,11856916922431) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (6485221/16777216:ℚ) (2216844451943,2216844451969) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw272,pw273,pw274,pw274]⟩

private def pw275 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw275.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw275 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_leaf box_10101 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt66 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw276 := cornerPower qLo qHi (27086833/33554432:ℚ) (7122159636600,7122159636620) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (31633423/33554432:ℚ) (9107917562722,9107917562731) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1921009/33554432:ℚ) (107430377665,107430377672) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (10309617/33554432:ℚ) (1540618303056,1540618303078) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw15,pw262,![pw276,pw277,pw278,pw279]⟩

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_leaf box_101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt65 pt43 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw280 := cornerPower qLo qHi (30573277/33554432:ℚ) (8628891198421,8628891198433) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (36535587/33554432:ℚ) (11444321170005,11444321170018) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (5407453/33554432:ℚ) (553999871151,553999871165) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw280,pw281,pw282,pw282]⟩

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_leaf box_101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw283 := cornerPower qLo qHi (54999285/67108864:ℚ) (7294961994471,7294961994490) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (62441227/67108864:ℚ) (8920254947530,8920254947540) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (3720971/67108864:ℚ) (102115388647,102115388653) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (13056245/67108864:ℚ) (746710968014,746710968030) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw35,pw262,![pw283,pw284,pw285,pw286]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt68 pt44 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw287 := cornerPower qLo qHi (110824189/134217728:ℚ) (7381935311588,7381935311606) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (124056835/134217728:ℚ) (8826965363125,8826965363135) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (15004931/134217728:ℚ) (310304385305,310304385316) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (18549501/134217728:ℚ) (434270323006,434270323018) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw52,pw262,![pw287,pw288,pw289,pw290]⟩

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt70 pt58 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def box_101110110 : RayRectangle := box_10111011.half true false

private def pw291 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (103851301/134217728:ℚ) (6659451191687,6659451191708) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (114252507/134217728:ℚ) (7747135532138,7747135532154) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (21977819/134217728:ℚ) (568193658570,568193658584) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (28353829/134217728:ℚ) (850817128770,850817128787) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw52,pw291,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (13084615/16777216:ℚ) (6743558304706,6743558304727) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (14178361/16777216:ℚ) (7658592520336,7658592520353) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (3692601/16777216:ℚ) (907957339261,907957339279) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (2598855/16777216:ℚ) (520330022630,520330022643) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw7,pw291,![pw296,pw297,pw298,pw299]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt72 pt63 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half true true

private def pw300 := cornerPower qLo qHi (6978113/8388608:ℚ) (7469288475675,7469288475692) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (7701951/8388608:ℚ) (8734038253125,8734038253136) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1410495/8388608:ℚ) (592562894095,592562894109) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (686657/8388608:ℚ) (189332396878,189332396886) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw7,pw262,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw304.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw304 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt71 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 true check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw305 := cornerPower qLo qHi (61972173/67108864:ℚ) (8814282872072,8814282872082) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (72245555/67108864:ℚ) (11240052023488,11240052023500) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (3251917/67108864:ℚ) (82479156109,82479156114) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw305,pw306,pw307,pw307]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt70 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def box_101111100 : RayRectangle := box_10111110.half false false

private def pw308 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (58485729/67108864:ℚ) (8041373271132,8041373271147) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (67343391/67108864:ℚ) (10055446664059,10055446664062) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (234527/67108864:ℚ) (1277619886,1277619889) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (8154081/67108864:ℚ) (354093222649,354093222660) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw35,pw308,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (117797077/134217728:ℚ) (8131518710363,8131518710378) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (133861163/134217728:ℚ) (9957926357449,9957926357452) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (8032043/134217728:ℚ) (115243501693,115243501699) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (8745173/134217728:ℚ) (131876901173,131876901180) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw52,pw308,![pw313,pw314,pw315,pw316]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw275.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw275 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111100 : CornerCheck form profiles criticalQ box_101111100 :=
  cornerCheck_leaf box_101111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt76 pt71 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_101111101 : RayRectangle := box_10111110.half false true

private def pw317 := cornerPower qLo qHi (14827837/16777216:ℚ) (8222034497640,8222034497654) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (16629443/16777216:ℚ) (9860757260866,9860757260869) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (1949379/16777216:ℚ) (329867575993,329867576003) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (147773/16777216:ℚ) (5529734099,5529734103) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw7,pw308,![pw317,pw318,pw319,pw320]⟩

private theorem check_101111101 : CornerCheck form profiles criticalQ box_101111101 :=
  cornerCheck_leaf box_101111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_split box_10111110 false check_101111100 check_101111101

private def box_10111111 : RayRectangle := box_1011111.half true true

private def box_101111110 : RayRectangle := box_10111111.half false false

private def pw321 := cornerPower qLo qHi (124769965/134217728:ℚ) (8907523128883,8907523128893) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (143665491/134217728:ℚ) (11138427417528,11138427417539) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1059155/134217728:ℚ) (4645805579,4645805582) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw52,pw0,![pw321,pw322,pw323,pw323]⟩

private def pw324 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw324.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw324 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111110 : CornerCheck form profiles criticalQ box_101111110 :=
  cornerCheck_leaf box_101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt75 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_101111111 : RayRectangle := box_10111111.half false true

private def pw325 := cornerPower qLo qHi (1962431/2097152:ℚ) (9001124998796,9001124998806) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (2231873/2097152:ℚ) (11037143867834,11037143867844) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (134721/2097152:ℚ) (128948486122,128948486129) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw325,pw326,pw327,pw327]⟩

private theorem check_101111111 : CornerCheck form profiles criticalQ box_101111111 :=
  cornerCheck_leaf box_101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_split box_10111111 false check_101111110 check_101111111

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 true check_10111110 check_10111111

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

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

private def pw328 := cornerPower qLo qHi (35731859/67108864:ℚ) (3682623222569,3682623222596) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (31377005/67108864:ℚ) (2997060200778,2997060200805) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (39765613/67108864:ℚ) (4362968491598,4362968491625) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (27343251/67108864:ℚ) (2409772184708,2409772184734) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (37475081/67108864:ℚ) (3971415779595,3971415779623) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (33828087/67108864:ℚ) (3376523490006,3376523490034) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (38022391/67108864:ℚ) (4063737228641,4063737228669) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (24892169/67108864:ℚ) (2076488233706,2076488233731) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw35,pw52,![pw332,pw333,pw334,pw335]⟩

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_leaf box_110000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt33 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw336 := cornerPower qLo qHi (39218303/67108864:ℚ) (4268176507288,4268176507316) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (36279169/67108864:ℚ) (3772426306784,3772426306812) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (22441087/67108864:ℚ) (1761879827531,1761879827555) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw336,pw337,pw337,pw338]⟩

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_leaf box_110000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw339 := cornerPower qLo qHi (20021961/33554432:ℚ) (4411464709693,4411464709720) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (17726775/33554432:ℚ) (3637264965400,3637264965428) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (21921079/33554432:ℚ) (5092833870136,5092833870162) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (7439049/33554432:ℚ) (918472303574,918472303591) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw339,pw340,pw341,pw342]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt20 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw343 := cornerPower qLo qHi (77610987/134217728:ℚ) (4197189120496,4197189120523) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (73383957/134217728:ℚ) (3840687331868,3840687331895) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (64995349/134217728:ℚ) (3168484296684,3168484296712) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (52445163/134217728:ℚ) (2255120541276,2255120541302) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (81097431/134217728:ℚ) (4499930321390,4499930321417) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (78286121/134217728:ℚ) (4255204955075,4255204955103) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (61508905/134217728:ℚ) (2903359177194,2903359177221) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (47542999/134217728:ℚ) (1930280646109,1930280646133) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw52,pw142,![pw347,pw348,pw349,pw350]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt39 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def box_11000010010 : RayRectangle := box_1100001001.half false false

private def pw351 := cornerPower qLo qHi (161369243/268435456:ℚ) (4463679333662,4463679333689) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (157397861/268435456:ℚ) (4290823254731,4290823254758) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (115454821/268435456:ℚ) (2625582492295,2625582492322) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (102648987/268435456:ℚ) (2179222611031,2179222611056) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw124,pw142,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (168342131/268435456:ℚ) (4773226158896,4773226158923) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (167202189/268435456:ℚ) (4722098120616,4722098120643) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (108481933/268435456:ℚ) (2378729457143,2378729457169) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (92844659/268435456:ℚ) (1858663667573,1858663667597) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw124,pw15,![pw355,pw356,pw357,pw358]⟩

private def gap40Cap : ℚ := pw159.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000010010 : CornerCheck form profiles criticalQ box_11000010010 :=
  cornerCheck_leaf box_11000010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt42 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11000010011 : RayRectangle := box_1100001001.half false true

private def pw359 := cornerPower qLo qHi (84583875/134217728:ℚ) (4810383101117,4810383101143) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (83188285/134217728:ℚ) (4685194955612,4685194955639) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (58022461/134217728:ℚ) (2646883846910,2646883846937) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (42640835/134217728:ℚ) (1624477666324,1624477666347) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw359,pw360,pw361,pw362]⟩

private def gap41Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw160.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000010011 : CornerCheck form profiles criticalQ box_11000010011 :=
  cornerCheck_leaf box_11000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt86 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_split box_1100001001 false check_11000010010 check_11000010011

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw363 := cornerPower qLo qHi (42704747/67108864:ℚ) (4885015464214,4885015464240) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (41181333/67108864:ℚ) (4611709747995,4611709748022) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (32792725/67108864:ℚ) (3214199947865,3214199947893) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (17538923/67108864:ℚ) (1192121067134,1192121067154) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw363,pw364,pw365,pw366]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt89 pt83 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw367 := cornerPower qLo qHi (21765183/33554432:ℚ) (5035548151742,5035548151769) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (20177857/33554432:ℚ) (4466030067857,4466030067885) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (4987967/33554432:ℚ) (487445792042,487445792055) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw367,pw368,pw368,pw369]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt90 pt84 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw370 := cornerPower qLo qHi (5211895/8388608:ℚ) (4703242552440,4703242552466) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (4225289/8388608:ℚ) (3372446748293,3372446748321) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (7371017/8388608:ℚ) (8146753267179,8146753267193) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (30985/8388608:ℚ) (1394818999,1394819002) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw370,pw371,pw372,pw373]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt84 pt21 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw374 := cornerPower qLo qHi (11295401/16777216:ℚ) (5341638934972,5341638934998) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (9676119/16777216:ℚ) (4179884980218,4179884980245) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (13870423/16777216:ℚ) (7396636003764,7396636003782) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (1287511/16777216:ℚ) (170929108817,170929108824) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw374,pw375,pw376,pw377]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def box_1100100000 : RayRectangle := box_110010000.half false false

private def box_11001000000 : RayRectangle := box_1100100000.half true false

private def box_110010000000 : RayRectangle := box_11001000000.half false false

private def box_1100100000000 : RayRectangle := box_110010000000.half true false

private def pw378 := cornerPower qLo qHi (335858643/536870912:ℚ) (4754687591841,4754687591868) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (335229997/536870912:ℚ) (4740589747117,4740589747144) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (209400877/536870912:ℚ) (2248653291713,2248653291739) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (193252307/536870912:ℚ) (1980069884592,1980069884617) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw159,pw15,![pw378,pw379,pw380,pw381]⟩

private def pw382 := cornerPower qLo qHi (342831531/536870912:ℚ) (4912092714586,4912092714612) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (345034325/536870912:ℚ) (4962210670013,4962210670039) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (202427989/536870912:ℚ) (2131135054046,2131135054071) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (183447979/536870912:ℚ) (1823231157427,1823231157451) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw159,pw202,![pw382,pw383,pw384,pw385]⟩

private def gap42Cap : ℚ := pw200.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_uniform pw200 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100100000000 : CornerCheck form profiles criticalQ box_1100100000000 :=
  cornerCheck_leaf box_1100100000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt52 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100100000001 : RayRectangle := box_110010000000.half true true

private def pw386 := cornerPower qLo qHi (349804419/536870912:ℚ) (5071381860458,5071381860484) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (354838653/536870912:ℚ) (5187546521254,5187546521280) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (195455101/536870912:ℚ) (2015961409441,2015961409466) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (173643651/536870912:ℚ) (1671221453631,1671221453654) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw159,pw187,![pw386,pw387,pw388,pw389]⟩

private theorem check_1100100000001 : CornerCheck form profiles criticalQ box_1100100000001 :=
  cornerCheck_leaf box_1100100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110010000000 : CornerCheck form profiles criticalQ box_110010000000 :=
  cornerCheck_split box_110010000000 true check_1100100000000 check_1100100000001

private def box_110010000001 : RayRectangle := box_11001000000.half false true

private def pw390 := cornerPower qLo qHi (175315019/268435456:ℚ) (5090366366166,5090366366192) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (177006517/268435456:ℚ) (5168428893245,5168428893271) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (101509045/268435456:ℚ) (2140990033746,2140990033771) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (83040331/268435456:ℚ) (1557331538022,1557331538045) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw124,pw187,![pw390,pw391,pw392,pw393]⟩

private def gap43Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw201.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw201 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110010000001 : CornerCheck form profiles criticalQ box_110010000001 :=
  cornerCheck_leaf box_110010000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt96 pt88 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11001000000 : CornerCheck form profiles criticalQ box_11001000000 :=
  cornerCheck_split box_11001000000 false check_110010000000 check_110010000001

private def box_11001000001 : RayRectangle := box_1100100000.half true true

private def box_110010000010 : RayRectangle := box_11001000001.half false false

private def box_1100100000100 : RayRectangle := box_110010000010.half true false

private def pw394 := cornerPower qLo qHi (356777307/536870912:ℚ) (5232539349175,5232539349200) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (364642981/536870912:ℚ) (5416554342055,5416554342080) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (188482213/536870912:ℚ) (1903166727648,1903166727672) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (163839323/536870912:ℚ) (1524152201801,1524152201823) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw159,pw221,![pw394,pw395,pw396,pw397]⟩

private theorem check_1100100000100 : CornerCheck form profiles criticalQ box_1100100000100 :=
  cornerCheck_leaf box_1100100000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt56 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1100100000101 : RayRectangle := box_110010000010.half true true

private def pw398 := cornerPower qLo qHi (363750195/536870912:ℚ) (5395549936685,5395549936710) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (374447309/536870912:ℚ) (5649192821669,5649192821694) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (181509325/536870912:ℚ) (1792787159594,1792787159618) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (154034995/536870912:ℚ) (1382144119810,1382144119831) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw159,pw174,![pw398,pw399,pw400,pw401]⟩

private theorem check_1100100000101 : CornerCheck form profiles criticalQ box_1100100000101 :=
  cornerCheck_leaf box_1100100000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_110010000010 : CornerCheck form profiles criticalQ box_110010000010 :=
  cornerCheck_split box_110010000010 true check_1100100000100 check_1100100000101

private def box_110010000011 : RayRectangle := box_11001000001.half false true

private def pw402 := cornerPower qLo qHi (182287907/268435456:ℚ) (5414973069293,5414973069318) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (186810845/268435456:ℚ) (5629463411300,5629463411325) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (94536157/268435456:ℚ) (1912619280986,1912619281011) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (73236003/268435456:ℚ) (1276140497400,1276140497421) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw124,pw174,![pw402,pw403,pw404,pw405]⟩

private theorem check_110010000011 : CornerCheck form profiles criticalQ box_110010000011 :=
  cornerCheck_leaf box_110010000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11001000001 : CornerCheck form profiles criticalQ box_11001000001 :=
  cornerCheck_split box_11001000001 false check_110010000010 check_110010000011

private theorem check_1100100000 : CornerCheck form profiles criticalQ box_1100100000 :=
  cornerCheck_split box_1100100000 true check_11001000000 check_11001000001

private def box_1100100001 : RayRectangle := box_110010000.half false true

private def box_11001000010 : RayRectangle := box_1100100001.half true false

private def pw406 := cornerPower qLo qHi (88070319/134217728:ℚ) (5128413853661,5128413853687) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (88090449/134217728:ℚ) (5130271851879,5130271851905) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (54536017/134217728:ℚ) (2399270517935,2399270517961) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (37738671/134217728:ℚ) (1338593657083,1338593657104) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw52,pw187,![pw406,pw407,pw408,pw409]⟩

private theorem check_11001000010 : CornerCheck form profiles criticalQ box_11001000010 :=
  cornerCheck_leaf box_11001000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt97 pt89 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11001000011 : RayRectangle := box_1100100001.half true true

private def pw410 := cornerPower qLo qHi (91556763/134217728:ℚ) (5453896551426,5453896551452) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (92992613/134217728:ℚ) (5590081073319,5590081073343) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (51049573/134217728:ℚ) (2160750284345,2160750284371) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (32836507/134217728:ℚ) (1073668061956,1073668061975) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw52,pw174,![pw410,pw411,pw412,pw413]⟩

private theorem check_11001000011 : CornerCheck form profiles criticalQ box_11001000011 :=
  cornerCheck_leaf box_11001000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_1100100001 : CornerCheck form profiles criticalQ box_1100100001 :=
  cornerCheck_split box_1100100001 true check_11001000010 check_11001000011

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_split box_110010000 false check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw414 := cornerPower qLo qHi (46191191/67108864:ℚ) (5532051709554,5532051709579) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (46083497/67108864:ℚ) (5511622986475,5511622986501) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (29306281/67108864:ℚ) (2689676795153,2689676795179) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (12636759/67108864:ℚ) (709044773830,709044773846) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw35,pw174,![pw414,pw415,pw416,pw417]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt102 pt90 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def box_1100100100 : RayRectangle := box_110010010.half false false

private def box_11001001000 : RayRectangle := box_1100100100.half true false

private def box_110010010000 : RayRectangle := box_11001001000.half false false

private def pw418 := cornerPower qLo qHi (377695971/536870912:ℚ) (5727071492452,5727071492477) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (394055965/536870912:ℚ) (6125204133361,6125204133384) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (167563549/536870912:ℚ) (1579427877917,1579427877939) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (134426339/536870912:ℚ) (1113849537964,1113849537984) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw159,pw244,![pw418,pw419,pw420,pw421]⟩

private theorem check_110010010000 : CornerCheck form profiles criticalQ box_110010010000 :=
  cornerCheck_leaf box_110010010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt62 pt99 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_110010010001 : RayRectangle := box_11001001000.half false true

private def pw422 := cornerPower qLo qHi (189260795/268435456:ℚ) (5746926333487,5746926333512) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (196615173/268435456:ℚ) (6104876115382,6104876115405) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (87563269/268435456:ℚ) (1693898384201,1693898384224) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (63431675/268435456:ℚ) (1016172837140,1016172837159) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw124,pw244,![pw422,pw423,pw424,pw425]⟩

private theorem check_110010010001 : CornerCheck form profiles criticalQ box_110010010001 :=
  cornerCheck_leaf box_110010010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt104 pt100 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11001001000 : CornerCheck form profiles criticalQ box_11001001000 :=
  cornerCheck_split box_11001001000 false check_110010010000 check_110010010001

private def box_11001001001 : RayRectangle := box_1100100100.half true true

private def pw426 := cornerPower qLo qHi (196233683/268435456:ℚ) (6086112549431,6086112549455) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (206419501/268435456:ℚ) (6594364790432,6594364790454) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (80590381/268435456:ℚ) (1485139585568,1485139585590) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (53627347/268435456:ℚ) (778739720152,778739720168) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw124,pw3,![pw426,pw427,pw428,pw429]⟩

private theorem check_11001001001 : CornerCheck form profiles criticalQ box_11001001001 :=
  cornerCheck_leaf box_11001001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1100100100 : CornerCheck form profiles criticalQ box_1100100100 :=
  cornerCheck_split box_1100100100 true check_11001001000 check_11001001001

private def box_1100100101 : RayRectangle := box_110010010.half false true

private def box_11001001010 : RayRectangle := box_1100100101.half true false

private def pw430 := cornerPower qLo qHi (95043207/134217728:ℚ) (5786712039639,5786712039663) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (97894777/134217728:ℚ) (6064294954426,6064294954450) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (47563129/134217728:ℚ) (1931576184912,1931576184936) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (27934343/134217728:ℚ) (830952806843,830952806860) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw52,pw244,![pw430,pw431,pw432,pw433]⟩

private theorem check_11001001010 : CornerCheck form profiles criticalQ box_11001001010 :=
  cornerCheck_leaf box_11001001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt105 pt102 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11001001011 : RayRectangle := box_1100100101.half true true

private def pw434 := cornerPower qLo qHi (98529651/134217728:ℚ) (6126747420222,6126747420245) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (102796941/134217728:ℚ) (6552609425893,6552609425915) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (44076685/134217728:ℚ) (1712027019724,1712027019747) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (23032179/134217728:ℚ) (611999487240,611999487255) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw434,pw435,pw436,pw437]⟩

private theorem check_11001001011 : CornerCheck form profiles criticalQ box_11001001011 :=
  cornerCheck_leaf box_11001001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1100100101 : CornerCheck form profiles criticalQ box_1100100101 :=
  cornerCheck_split box_1100100101 true check_11001001010 check_11001001011

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_split box_110010010 false check_1100100100 check_1100100101

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw438 := cornerPower qLo qHi (49677635/67108864:ℚ) (6208316121774,6208316121797) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (50985661/67108864:ℚ) (6469392775660,6469392775682) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (25819837/67108864:ℚ) (2200471387913,2200471387939) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (7734595/67108864:ℚ) (325658656627,325658656637) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw438,pw439,pw440,pw441]⟩

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_leaf box_110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt108 pt103 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw442 := cornerPower qLo qHi (25251627/33554432:ℚ) (6372644559686,6372644559709) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (25080021/33554432:ℚ) (6304140408702,6304140408724) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (16691413/33554432:ℚ) (3306354091699,3306354091726) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (85803/33554432:ℚ) (778726668,778726671) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw442,pw443,pw444,pw445]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt109 pt91 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw446 := cornerPower qLo qHi (23508405/33554432:ℚ) (5689589474427,5689589474451) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (22628939/33554432:ℚ) (5355938496830,5355938496856) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (18434635/33554432:ℚ) (3870142238270,3870142238297) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (2536885/33554432:ℚ) (166934158629,166934158637) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw15,pw174,![pw446,pw447,pw448,pw449]⟩

private def pw450 := cornerPower qLo qHi (3041753/4194304:ℚ) (6009533169695,6009533169719) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (2725415/4194304:ℚ) (5049539913691,5049539913717) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (3249703/4194304:ℚ) (6673603892094,6673603892115) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (628263/4194304:ℚ) (493366005397,493366005410) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw3,pw174,![pw450,pw451,pw452,pw453]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt111 pt93 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw454 := cornerPower qLo qHi (13038623/16777216:ℚ) (6706027962327,6706027962348) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (12127201/16777216:ℚ) (5978397166297,5978397166320) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (3738593/16777216:ℚ) (925946498349,925946498367) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw454,pw455,pw455,pw456]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt110 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw457 := cornerPower qLo qHi (11249409/16777216:ℚ) (5307207402169,5307207402195) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (7624959/16777216:ℚ) (2865353874975,2865353875002) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (22305023/16777216:ℚ) (15704805691638,15704805691689) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw457,pw458,pw459,pw458]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt92 pt23 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw460 := cornerPower qLo qHi (3030255/4194304:ℚ) (5973568389044,5973568389068) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (2212625/4194304:ℚ) (3628886237195,3628886237223) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (5358353/4194304:ℚ) (14743300107388,14743300107429) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw460,pw461,pw462,pw461]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt93 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw463 := cornerPower qLo qHi (23416421/33554432:ℚ) (5654344964292,5654344964317) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (18526619/33554432:ℚ) (3900794080380,3900794080408) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (35303835/33554432:ℚ) (10838851878304,10838851878313) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (10138011/33554432:ℚ) (1500171931370,1500171931392) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw262,pw15,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (25159643/33554432:ℚ) (6335891083058,6335891083081) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (20977701/33554432:ℚ) (4749854744324,4749854744351) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (33560613/33554432:ℚ) (10002919787472,10002919787475) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (12589093/33554432:ℚ) (2114431293215,2114431293240) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw262,pw174,![pw467,pw468,pw469,pw470]⟩

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_leaf box_1101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt112 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half true true

private def box_11011010 : RayRectangle := box_1101101.half false false

private def pw471 := cornerPower qLo qHi (49493667/67108864:ℚ) (6171915961463,6171915961486) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (42781021/67108864:ℚ) (4898851512256,4898851512282) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (59558237/67108864:ℚ) (8276345816862,8276345816876) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (17615197/67108864:ℚ) (1200348506226,1200348506246) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw291,pw174,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (52980111/67108864:ℚ) (6875061981310,6875061981330) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (47683185/67108864:ℚ) (5817928445193,5817928445217) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (56071793/67108864:ℚ) (7521712824081,7521712824098) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (22517361/67108864:ℚ) (1771380606695,1771380606719) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw291,pw3,![pw475,pw476,pw477,pw478]⟩

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_leaf box_11011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt113 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11011011 : RayRectangle := box_1101101.half false true

private def pw479 := cornerPower qLo qHi (26902865/33554432:ℚ) (7045643969893,7045643969913) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (23428783/33554432:ℚ) (5659076875229,5659076875253) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (31817391/33554432:ℚ) (9192012853922,9192012853930) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (15040175/33554432:ℚ) (2803143429826,2803143429853) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw262,pw3,![pw479,pw480,pw481,pw482]⟩

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_leaf box_11011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt119 pt117 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 false check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half true false

private def pw483 := cornerPower qLo qHi (12992631/16777216:ℚ) (6668574979469,6668574979491) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (10076041/16777216:ℚ) (4456991451540,4456991451567) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (20561801/16777216:ℚ) (13804401353147,13804401353180) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw0,pw174,![pw483,pw484,pw485,pw484]⟩

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_leaf box_1101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt115 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half true true

private def box_11011110 : RayRectangle := box_1101111.half false false

private def pw486 := cornerPower qLo qHi (51144905/67108864:ℚ) (6501447637885,6501447637907) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (41129783/67108864:ℚ) (4602563348528,4602563348555) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (74684215/67108864:ℚ) (11847311771360,11847311771377) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (32741175/67108864:ℚ) (3206195280768,3206195280796) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw308,pw174,![pw486,pw487,pw488,pw489]⟩

private def pw490 := cornerPower qLo qHi (54631349/67108864:ℚ) (7217764024640,7217764024659) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (46031947/67108864:ℚ) (5501854222869,5501854222894) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (71197771/67108864:ℚ) (10982776738714,10982776738723) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (37643339/67108864:ℚ) (3999714518308,3999714518336) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw308,pw3,![pw490,pw491,pw492,pw493]⟩

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_leaf box_11011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt120 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11011111 : RayRectangle := box_1101111.half false true

private def pw494 := cornerPower qLo qHi (6932121/8388608:ℚ) (7391412454863,7391412454881) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (5650791/8388608:ℚ) (5346272551703,5346272551729) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (9845095/8388608:ℚ) (12888502496758,12888502496783) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw494,pw495,pw496,pw495]⟩

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_leaf box_11011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt121 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 false check_11011110 check_11011111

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

private def box_11100000 : RayRectangle := box_1110000.half false false

private def box_111000000 : RayRectangle := box_11100000.half true false

private def pw497 := cornerPower qLo qHi (105502539/134217728:ℚ) (6828054368771,6828054368792) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (112601269/134217728:ℚ) (7570425713420,7570425713437) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (37103797/134217728:ℚ) (1303077865719,1303077865740) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (13227851/134217728:ℚ) (254108740360,254108740370) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw52,pw291,![pw497,pw498,pw499,pw500]⟩

private theorem check_111000000 : CornerCheck form profiles criticalQ box_111000000 :=
  cornerCheck_leaf box_111000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt73 pt108 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111000001 : RayRectangle := box_11100000.half true true

private def pw501 := cornerPower qLo qHi (112475427/134217728:ℚ) (7557020318402,7557020318420) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (122405597/134217728:ℚ) (8641474623487,8641474623498) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (30130909/134217728:ℚ) (936871560119,936871560137) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (3423523/134217728:ℚ) (29827797472,29827797476) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw52,pw262,![pw501,pw502,pw503,pw504]⟩

private theorem check_111000001 : CornerCheck form profiles criticalQ box_111000001 :=
  cornerCheck_leaf box_111000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt74 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_split box_11100000 true check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half false true

private def box_111000010 : RayRectangle := box_11100001.half true false

private def pw505 := cornerPower qLo qHi (53164079/67108864:ℚ) (6912938117682,6912938117702) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (55887825/67108864:ℚ) (7482636253807,7482636253825) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (22333393/67108864:ℚ) (1748497474575,1748497474598) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (2832431/67108864:ℚ) (66264050326,66264050331) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw35,pw291,![pw505,pw506,pw507,pw508]⟩

private theorem check_111000010 : CornerCheck form profiles criticalQ box_111000010 :=
  cornerCheck_leaf box_111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt125 pt109 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111000011 : RayRectangle := box_11100001.half true true

private def pw509 := cornerPower qLo qHi (56650523/67108864:ℚ) (7645129683603,7645129683620) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (60789989/67108864:ℚ) (8549275489749,8549275489761) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (18846949/67108864:ℚ) (1336077448746,1336077448768) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (2069733/67108864:ℚ) (40302755402,40302755406) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw35,pw262,![pw509,pw510,pw511,pw512]⟩

private theorem check_111000011 : CornerCheck form profiles criticalQ box_111000011 :=
  cornerCheck_leaf box_111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt126 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_split box_11100001 true check_111000010 check_111000011

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw513 := cornerPower qLo qHi (26994849/33554432:ℚ) (7083863674701,7083863674721) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (27531103/33554432:ℚ) (7308194005950,7308194005968) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (14948191/33554432:ℚ) (2776019944206,2776019944233) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (2365279/33554432:ℚ) (149394009048,149394009055) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw15,pw291,![pw513,pw514,pw515,pw516]⟩

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_leaf box_11100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt127 pt110 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw517 := cornerPower qLo qHi (28738071/33554432:ℚ) (7822476416283,7822476416299) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (29982185/33554432:ℚ) (8365974820992,8365974821005) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (13204969/33554432:ℚ) (2280711572930,2280711572956) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (4816361/33554432:ℚ) (461134588914,461134588926) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw15,pw262,![pw517,pw518,pw519,pw520]⟩

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_leaf box_11100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt128 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw521 := cornerPower qLo qHi (119448315/134217728:ℚ) (8312919560949,8312919560962) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (132209925/134217728:ℚ) (9763940277301,9763940277305) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (23158021/134217728:ℚ) (617307764264,617307764279) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (6380805/134217728:ℚ) (80020003995,80020004000) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw52,pw308,![pw521,pw522,pw523,pw524]⟩

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_leaf box_111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt78 pt126 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw525 := cornerPower qLo qHi (60136967/67108864:ℚ) (8404172838779,8404172838792) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (65692153/67108864:ℚ) (9667476317711,9667476317716) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (15360505/67108864:ℚ) (966118949113,966118949131) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (6971897/67108864:ℚ) (276249837963,276249837973) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw35,pw308,![pw525,pw526,pw527,pw528]⟩

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_leaf box_111001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt131 pt128 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def pw529 := cornerPower qLo qHi (126421203/134217728:ℚ) (9095087493309,9095087493318) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (142014253/134217728:ℚ) (10936202191204,10936202191214) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (16185133/134217728:ℚ) (349868689172,349868689183) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw52,pw0,![pw529,pw530,pw531,pw531]⟩

private theorem check_111001010 : CornerCheck form profiles criticalQ box_111001010 :=
  cornerCheck_leaf box_111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt80 pt131 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111001011 : RayRectangle := box_11100101.half false true

private def box_1110010110 : RayRectangle := box_111001011.half true false

private def pw532 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (122934759/134217728:ℚ) (8700759329698,8700759329709) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (137112089/134217728:ℚ) (10343941319628,10343941319634) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (19671577/134217728:ℚ) (476636947600,476636947613) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (11282969/134217728:ℚ) (197493471000,197493471008) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw52,pw532,![pw533,pw534,pw535,pw536]⟩

private def pw537 := cornerPower qLo qHi (61880189/67108864:ℚ) (8793556040181,8793556040192) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (68143235/67108864:ℚ) (10245394460006,10245394460010) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (13617283/67108864:ℚ) (798202784152,798202784169) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (9422979/67108864:ℚ) (445322034083,445322034095) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw35,pw532,![pw537,pw538,pw539,pw540]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw324.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw324 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110010110 : CornerCheck form profiles criticalQ box_1110010110 :=
  cornerCheck_leaf box_1110010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt134 pt132 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1110010111 : RayRectangle := box_111001011.half true true

private def pw541 := cornerPower qLo qHi (63623411/67108864:ℚ) (9189409633070,9189409633078) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (70594317/67108864:ℚ) (10835603211144,10835603211153) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (11874061/67108864:ℚ) (642424265810,642424265825) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw541,pw542,pw543,pw543]⟩

private def pw544 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw544.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw544 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110010111 : CornerCheck form profiles criticalQ box_1110010111 :=
  cornerCheck_leaf box_1110010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt133 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111001011 : CornerCheck form profiles criticalQ box_111001011 :=
  cornerCheck_split box_111001011 true check_1110010110 check_1110010111

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def box_111001100 : RayRectangle := box_11100110.half true false

private def pw545 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (58393745/67108864:ℚ) (8021337238462,8021337238477) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (63241071/67108864:ℚ) (9102037136347,9102037136356) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (17103727/67108864:ℚ) (1145578857446,1145578857466) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (4520815/67108864:ℚ) (139032501539,139032501546) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw35,pw545,![pw546,pw547,pw548,pw549]⟩

private def pw550 := cornerPower qLo qHi (14804841/16777216:ℚ) (8201833365934,8201833365948) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (15603863/16777216:ℚ) (8914419541710,8914419541720) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (6166679/16777216:ℚ) (2046758686387,2046758686412) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (3020951/16777216:ℚ) (660502735304,660502735319) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw15,pw545,![pw550,pw551,pw552,pw553]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw275.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw275 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111001100 : CornerCheck form profiles criticalQ box_111001100 :=
  cornerCheck_leaf box_111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt137 pt130 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111001101 : RayRectangle := box_11100110.half true true

private def pw554 := cornerPower qLo qHi (30481293/33554432:ℚ) (8587779843467,8587779843478) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (32433267/33554432:ℚ) (9475611154835,9475611154842) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (11461747/33554432:ℚ) (1822285676298,1822285676322) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (7267443/33554432:ℚ) (885118107159,885118107177) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw15,pw308,![pw554,pw555,pw556,pw557]⟩

private def pw558 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw558.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw558 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111001101 : CornerCheck form profiles criticalQ box_111001101 :=
  cornerCheck_leaf box_111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt132 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11100110 : CornerCheck form profiles criticalQ box_11100110 :=
  cornerCheck_split box_11100110 true check_111001100 check_111001101

private def box_11100111 : RayRectangle := box_1110011.half true true

private def box_111001110 : RayRectangle := box_11100111.half true false

private def box_1110011100 : RayRectangle := box_111001110.half false false

private def pw559 := cornerPower qLo qHi (121099553/134217728:ℚ) (8495793279957,8495793279969) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (130558687/134217728:ℚ) (9571366301139,9571366301145) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (38283999/134217728:ℚ) (1369380626666,1369380626688) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (21506783/134217728:ℚ) (549013785512,549013785526) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw142,pw308,![pw559,pw560,pw561,pw562]⟩

private def pw563 := cornerPower qLo qHi (124585997/134217728:ℚ) (8886715585188,8886715585198) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (135460851/134217728:ℚ) (10147196202768,10147196202772) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (34797555/134217728:ℚ) (1177058524401,1177058524421) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (26408947/134217728:ℚ) (760191977321,760191977337) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw142,pw532,![pw563,pw564,pw565,pw566]⟩

private theorem check_1110011100 : CornerCheck form profiles criticalQ box_1110011100 :=
  cornerCheck_leaf box_1110011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt135 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1110011101 : RayRectangle := box_111001110.half false true

private def pw567 := cornerPower qLo qHi (3919113/4194304:ℚ) (8980236964822,8980236964832) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (4207351/4194304:ℚ) (10049347428183,10049347428186) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (1323767/4194304:ℚ) (1607585721176,1607585721198) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (1061623/4194304:ℚ) (1133102981038,1133102981058) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw15,pw532,![pw567,pw568,pw569,pw570]⟩

private theorem check_1110011101 : CornerCheck form profiles criticalQ box_1110011101 :=
  cornerCheck_leaf box_1110011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt141 pt139 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_111001110 : CornerCheck form profiles criticalQ box_111001110 :=
  cornerCheck_split box_111001110 false check_1110011100 check_1110011101

private def box_111001111 : RayRectangle := box_11100111.half true true

private def box_1110011110 : RayRectangle := box_111001111.half false false

private def pw571 := cornerPower qLo qHi (128072441/134217728:ℚ) (9284090447736,9284090447743) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (140363015/134217728:ℚ) (10735347757962,10735347757971) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (31311111/134217728:ℚ) (995696834850,995696834868) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw142,pw0,![pw571,pw572,pw573,pw573]⟩

private theorem check_1110011110 : CornerCheck form profiles criticalQ box_1110011110 :=
  cornerCheck_leaf box_1110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt136 pt141 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1110011111 : RayRectangle := box_111001111.half false true

private def pw574 := cornerPower qLo qHi (32224515/33554432:ℚ) (9379128975833,9379128975840) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (34884349/33554432:ℚ) (10635436668866,10635436668874) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (9718525/33554432:ℚ) (1402985448353,1402985448375) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw574,pw575,pw576,pw576]⟩

private theorem check_1110011111 : CornerCheck form profiles criticalQ box_1110011111 :=
  cornerCheck_leaf box_1110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt143 pt142 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111001111 : CornerCheck form profiles criticalQ box_111001111 :=
  cornerCheck_split box_111001111 false check_1110011110 check_1110011111

private theorem check_11100111 : CornerCheck form profiles criticalQ box_11100111 :=
  cornerCheck_split box_11100111 true check_111001110 check_111001111

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw577 := cornerPower qLo qHi (51328873/67108864:ℚ) (6538552037228,6538552037250) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (49334423/67108864:ℚ) (6140471556916,6140471556939) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (40945815/67108864:ℚ) (4569976995838,4569976995865) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (7391383/67108864:ℚ) (303054020645,303054020656) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw174,pw3,![pw577,pw578,pw579,pw580]⟩

private def pw581 := cornerPower qLo qHi (54815317/67108864:ℚ) (7256325120419,7256325120438) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (54236587/67108864:ℚ) (7135275158294,7135275158313) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (37459371/67108864:ℚ) (3968777354935,3968777354963) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (12293547/67108864:ℚ) (678765704491,678765704506) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw174,pw291,![pw581,pw582,pw583,pw584]⟩

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_leaf box_11101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt129 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def pw585 := cornerPower qLo qHi (58301761/67108864:ℚ) (8001319659591,8001319659606) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (59138751/67108864:ℚ) (8184144568871,8184144568885) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (33972927/67108864:ℚ) (3399466112047,3399466112075) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (17195711/67108864:ℚ) (1155359054480,1155359054500) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw174,pw262,![pw585,pw586,pw587,pw588]⟩

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_leaf box_11101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt130 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw589 := cornerPower qLo qHi (6955117/8388608:ℚ) (7430312810492,7430312810510) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (6676371/8388608:ℚ) (6963889293578,6963889293598) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (5627795/8388608:ℚ) (5311829976146,5311829976172) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (2482067/8388608:ℚ) (1451278424514,1451278424535) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw3,pw291,![pw589,pw590,pw591,pw592]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_leaf box_11101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt146 pt113 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw593 := cornerPower qLo qHi (14781845/16777216:ℚ) (8181650580808,8181650580822) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (14578283/16777216:ℚ) (8003793219153,8003793219167) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (10383979/16777216:ℚ) (4674803957122,4674803957149) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (6189675/16777216:ℚ) (2058869122072,2058869122097) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw3,pw262,![pw593,pw594,pw595,pw596]⟩

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_leaf box_11101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def box_111011000 : RayRectangle := box_11101100.half true false

private def pw597 := cornerPower qLo qHi (60044983/67108864:ℚ) (8383807559896,8383807559909) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (61589833/67108864:ℚ) (8728248115662,8728248115673) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (32229705/67108864:ℚ) (3127174433287,3127174433314) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (19646793/67108864:ℚ) (1427056539751,1427056539773) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw174,pw545,![pw597,pw598,pw599,pw600]⟩

private theorem check_111011000 : CornerCheck form profiles criticalQ box_111011000 :=
  cornerCheck_leaf box_111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt138 pt147 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111011001 : RayRectangle := box_11101100.half true true

private def pw601 := cornerPower qLo qHi (61788205/67108864:ℚ) (8772847223235,8772847223246) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (64040915/67108864:ℚ) (9285169223841,9285169223848) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (30486483/67108864:ℚ) (2863365844747,2863365844774) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (22097875/67108864:ℚ) (1719362822793,1719362822816) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw174,pw308,![pw601,pw602,pw603,pw604]⟩

private theorem check_111011001 : CornerCheck form profiles criticalQ box_111011001 :=
  cornerCheck_leaf box_111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_split box_11101100 true check_111011000 check_111011001

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw605 := cornerPower qLo qHi (978341/1048576:ℚ) (8959366846966,8959366846975) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (987739/1048576:ℚ) (9096158111767,9096158111776) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (594523/1048576:ℚ) (4068325618752,4068325618780) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (463451/1048576:ℚ) (2741438420063,2741438420090) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw3,pw308,![pw605,pw606,pw607,pw608]⟩

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_leaf box_11101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt151 pt149 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def box_111011100 : RayRectangle := box_11101110.half true false

private def box_1110111000 : RayRectangle := box_111011100.half false false

private def pw609 := cornerPower qLo qHi (122750791/134217728:ℚ) (8680131498288,8680131498300) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (128907449/134217728:ℚ) (9380211814386,9380211814393) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (53409977/134217728:ℚ) (2321228167393,2321228167419) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (36632761/134217728:ℚ) (1276955850417,1276955850438) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw187,pw308,![pw609,pw610,pw611,pw612]⟩

private def pw613 := cornerPower qLo qHi (126237235/134217728:ℚ) (9074119188520,9074119188529) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (133809613/134217728:ℚ) (9951849024143,9951849024147) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (49923533/134217728:ℚ) (2085697695144,2085697695169) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (41534925/134217728:ℚ) (1558209059569,1558209059591) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw187,pw532,![pw613,pw614,pw615,pw616]⟩

private theorem check_1110111000 : CornerCheck form profiles criticalQ box_1110111000 :=
  cornerCheck_leaf box_1110111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt142 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1110111001 : RayRectangle := box_111011100.half false true

private def pw617 := cornerPower qLo qHi (63531427/67108864:ℚ) (9168361274904,9168361274912) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (66491997/67108864:ℚ) (9854701886281,9854701886285) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (28743261/67108864:ℚ) (2608238544004,2608238544030) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (24548957/67108864:ℚ) (2031293285739,2031293285763) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw174,pw532,![pw617,pw618,pw619,pw620]⟩

private theorem check_1110111001 : CornerCheck form profiles criticalQ box_1110111001 :=
  cornerCheck_leaf box_1110111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt154 pt151 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_111011100 : CornerCheck form profiles criticalQ box_111011100 :=
  cornerCheck_split box_111011100 false check_1110111000 check_1110111001

private def box_111011101 : RayRectangle := box_11101110.half true true

private def box_1110111010 : RayRectangle := box_111011101.half false false

private def pw621 := cornerPower qLo qHi (129723679/134217728:ℚ) (9474524264619,9474524264626) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (138711777/134217728:ℚ) (10535870788061,10535870788067) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (46437089/134217728:ℚ) (1859600377017,1859600377041) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw187,pw0,![pw621,pw622,pw623,pw623]⟩

private theorem check_1110111010 : CornerCheck form profiles criticalQ box_1110111010 :=
  cornerCheck_leaf box_1110111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt144 pt154 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1110111011 : RayRectangle := box_111011101.half false true

private def pw624 := cornerPower qLo qHi (65274649/67108864:ℚ) (9570275369948,9570275369954) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (68943079/67108864:ℚ) (10436650966849,10436650966855) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (27000039/67108864:ℚ) (2362007471106,2362007471132) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw174,pw0,![pw624,pw625,pw626,pw626]⟩

private theorem check_1110111011 : CornerCheck form profiles criticalQ box_1110111011 :=
  cornerCheck_leaf box_1110111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt156 pt155 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111011101 : CornerCheck form profiles criticalQ box_111011101 :=
  cornerCheck_split box_111011101 false check_1110111010 check_1110111011

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_split box_11101110 true check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half false true

private def box_111011110 : RayRectangle := box_11101111.half true false

private def pw627 := cornerPower qLo qHi (32178523/33554432:ℚ) (9357921155280,9357921155287) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (32833189/33554432:ℚ) (9661465031001,9661465031006) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (18153125/33554432:ℚ) (3776890489075,3776890489103) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (16055973/33554432:ℚ) (3109084195125,3109084195153) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw3,pw532,![pw627,pw628,pw629,pw630]⟩

private theorem check_111011110 : CornerCheck form profiles criticalQ box_111011110 :=
  cornerCheck_leaf box_111011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt155 pt152 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111011111 : RayRectangle := box_11101111.half true true

private def pw631 := cornerPower qLo qHi (16525067/16777216:ℚ) (9762841295842,9762841295847) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (17029365/16777216:ℚ) (10239252944525,10239252944530) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (8640757/16777216:ℚ) (3493529067581,3493529067609) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw631,pw632,pw633,pw633]⟩

private theorem check_111011111 : CornerCheck form profiles criticalQ box_111011111 :=
  cornerCheck_leaf box_111011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt157 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_split box_11101111 true check_111011110 check_111011111

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def box_111100000 : RayRectangle := box_11110000.half true false

private def pw634 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (26948857/33554432:ℚ) (7064744283416,7064744283436) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (25479943/33554432:ℚ) (6464209922472,6464209922494) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (23382791/33554432:ℚ) (5641479509576,5641479509600) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (8702727/33554432:ℚ) (1177774496181,1177774496201) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw3,pw634,![pw635,pw636,pw637,pw638]⟩

private def pw639 := cornerPower qLo qHi (54723333/67108864:ℚ) (7237035093645,7237035093663) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (50134267/67108864:ℚ) (6299006828275,6299006828298) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (54328571/67108864:ℚ) (7154464716668,7154464716688) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (24968443/67108864:ℚ) (2086581950832,2086581950857) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw291,pw634,![pw639,pw640,pw641,pw642]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_leaf box_111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt160 pt119 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half true true

private def pw643 := cornerPower qLo qHi (56466555/67108864:ℚ) (7605817303985,7605817304002) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (52585349/67108864:ℚ) (6794046203230,6794046203251) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (27419525/67108864:ℚ) (2420435086314,2420435086340) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw291,pw291,![pw643,pw644,pw644,pw645]⟩

private def pw646 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (9/16:ℚ) (5/8:ℚ) pw646.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw646 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_leaf box_111100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt148 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 true check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half false true

private def box_111100010 : RayRectangle := box_11110001.half true false

private def pw647 := cornerPower qLo qHi (6943619/8388608:ℚ) (7410853212521,7410853212539) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (6163581/8388608:ℚ) (6135387587109,6135387587132) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (7736445/8388608:ℚ) (8796117301529,8796117301539) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (4066429/8388608:ℚ) (3173702493443,3173702493471) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw262,pw634,![pw647,pw648,pw649,pw650]⟩

private theorem check_111100010 : CornerCheck form profiles criticalQ box_111100010 :=
  cornerCheck_leaf box_111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt161 pt120 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111100011 : RayRectangle := box_11110001.half true true

private def pw651 := cornerPower qLo qHi (28646087/33554432:ℚ) (7782829356152,7782829356168) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (25879865/33554432:ℚ) (6625755895248,6625755895269) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (30074169/33554432:ℚ) (8406691647119,8406691647132) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (17491257/33554432:ℚ) (3560970284843,3560970284871) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw262,pw291,![pw651,pw652,pw653,pw654]⟩

private theorem check_111100011 : CornerCheck form profiles criticalQ box_111100011 :=
  cornerCheck_leaf box_111100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt162 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_split box_11110001 true check_111100010 check_111100011

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw655 := cornerPower qLo qHi (59952999/67108864:ℚ) (8363460522468,8363460522481) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (57487513/67108864:ℚ) (7824929426929,7824929426945) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (49098905/67108864:ℚ) (6094074808486,6094074808509) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (32321689/67108864:ℚ) (3141332021959,3141332021986) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw291,pw262,![pw655,pw656,pw657,pw658]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_leaf box_11110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt149 pt162 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def pw659 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (58209777/67108864:ℚ) (7981320546597,7981320546612) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (55036431/67108864:ℚ) (7302772565920,7302772565939) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (50842127/67108864:ℚ) (6440550377707,6440550377729) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (29870607/67108864:ℚ) (2772227562226,2772227562253) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw291,pw659,![pw660,pw661,pw662,pw663]⟩

private def pw664 := cornerPower qLo qHi (14758849/16777216:ℚ) (8161486154102,8161486154116) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (13552703/16777216:ℚ) (7129901430482,7129901430501) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (14601279/16777216:ℚ) (8023813079923,8023813079938) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (9358399/16777216:ℚ) (3964449960304,3964449960332) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw262,pw659,![pw664,pw665,pw666,pw667]⟩

private def gap50Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw304.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw304 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_leaf box_111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt166 pt164 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half true true

private def pw668 := cornerPower qLo qHi (30389309/33554432:ℚ) (8546740996512,8546740996524) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (28330947/33554432:ℚ) (7647562022467,7647562022484) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (19942339/33554432:ℚ) (4383691724482,4383691724510) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw262,pw262,![pw668,pw669,pw669,pw670]⟩

private def pw671 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap51Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw671.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw671 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_leaf box_111100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt166 pt165 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 true check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def box_11110100 : RayRectangle := box_1111010.half false false

private def box_111101000 : RayRectangle := box_11110100.half true false

private def pw672 := cornerPower qLo qHi (56374571/67108864:ℚ) (7586189176810,7586189176827) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (48483029/67108864:ℚ) (5973363153000,5973363153024) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (69454549/67108864:ℚ) (10559635361315,10559635361322) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (40094421/67108864:ℚ) (4420285512275,4420285512302) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw308,pw634,![pw672,pw673,pw674,pw675]⟩

private theorem check_111101000 : CornerCheck form profiles criticalQ box_111101000 :=
  cornerCheck_leaf box_111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt163 pt123 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111101001 : RayRectangle := box_11110100.half true true

private def pw676 := cornerPower qLo qHi (58117793/67108864:ℚ) (7961339911584,7961339911599) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (50934111/67108864:ℚ) (6459028602499,6459028602521) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (67711327/67108864:ℚ) (10142661543251,10142661543255) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (42545503/67108864:ℚ) (4856175302393,4856175302419) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw308,pw291,![pw676,pw677,pw678,pw679]⟩

private theorem check_111101001 : CornerCheck form profiles criticalQ box_111101001 :=
  cornerCheck_leaf box_111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_split box_11110100 true check_111101000 check_111101001

private def box_11110101 : RayRectangle := box_1111010.half false true

private def box_111101010 : RayRectangle := box_11110101.half true false

private def pw680 := cornerPower qLo qHi (28600095/33554432:ℚ) (7763033720257,7763033720273) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (23828705/33554432:ℚ) (5812944742662,5812944742686) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (38508769/33554432:ℚ) (12439307445944,12439307445965) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw0,pw634,![pw680,pw681,pw682,pw681]⟩

private theorem check_111101010 : CornerCheck form profiles criticalQ box_111101010 :=
  cornerCheck_leaf box_111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt169 pt124 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111101011 : RayRectangle := box_11110101.half true true

private def pw683 := cornerPower qLo qHi (14735853/16777216:ℚ) (8141340097682,8141340097697) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (12527123/16777216:ℚ) (6293874791492,6293874791514) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (18818579/16777216:ℚ) (11996020935992,11996020936009) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw0,pw291,![pw683,pw684,pw685,pw684]⟩

private theorem check_111101011 : CornerCheck form profiles criticalQ box_111101011 :=
  cornerCheck_leaf box_111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt170 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_split box_11110101 true check_111101010 check_111101011

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 false check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def box_111101100 : RayRectangle := box_11110110.half true false

private def pw686 := cornerPower qLo qHi (59861015/67108864:ℚ) (8343131738107,8343131738120) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (53385193/67108864:ℚ) (6958563580467,6958563580487) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (65968105/67108864:ℚ) (9731920705963,9731920705967) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (44996585/67108864:ℚ) (5307010932686,5307010932712) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw308,pw659,![pw686,pw687,pw688,pw689]⟩

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_leaf box_111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt167 pt170 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111101101 : RayRectangle := box_11110110.half true true

private def pw690 := cornerPower qLo qHi (61604237/67108864:ℚ) (8731483678703,8731483678714) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (55836275/67108864:ℚ) (7471700017346,7471700017364) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (64224883/67108864:ℚ) (9327480699268,9327480699276) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (47447667/67108864:ℚ) (5772448709047,5772448709071) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw308,pw262,![pw690,pw691,pw692,pw693]⟩

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_leaf box_111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt168 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 true check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half false true

private def box_111101110 : RayRectangle := box_11110111.half true false

private def pw694 := cornerPower qLo qHi (30343317/33554432:ℚ) (8526248791959,8526248791971) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (26279787/33554432:ℚ) (6788768813943,6788768813963) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (36765547/33554432:ℚ) (11558699384096,11558699384110) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw0,pw659,![pw694,pw695,pw696,pw695]⟩

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_leaf box_111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt173 pt172 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111101111 : RayRectangle := box_11110111.half true true

private def pw697 := cornerPower qLo qHi (1950933/2097152:ℚ) (8917680403305,8917680403314) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (1719083/2097152:ℚ) (7297352610908,7297352610927) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (2243371/2097152:ℚ) (11127401087560,11127401087571) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw0,pw262,![pw697,pw698,pw699,pw698]⟩

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_leaf box_111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt174 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_split box_11110111 true check_111101110 check_111101111

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw700 := cornerPower qLo qHi (63439443/67108864:ℚ) (9147330735854,9147330735863) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (62389677/67108864:ℚ) (8908585545352,8908585545362) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (45612461/67108864:ℚ) (5422599412343,5422599412368) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (37223853/67108864:ℚ) (3929300796101,3929300796128) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw291,pw308,![pw700,pw701,pw702,pw703]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt152 pt165 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw704 := cornerPower qLo qHi (32132531/33554432:ℚ) (9336731058607,9336731058614) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (30782029/33554432:ℚ) (8722459395472,8722459395483) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (26587725/33554432:ℚ) (6915281748457,6915281748477) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (22393421/33554432:ℚ) (5267856222432,5267856222458) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw262,pw308,![pw704,pw705,pw706,pw707]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt177 pt168 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw708 := cornerPower qLo qHi (66925887/67108864:ℚ) (9956819367348,9956819367351) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (67291841/67108864:ℚ) (10043249558225,10043249558229) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (42126017/67108864:ℚ) (4780505740671,4780505740697) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw291,pw0,![pw708,pw709,pw710,pw710]⟩

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_leaf box_11111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt159 pt177 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw711 := cornerPower qLo qHi (65182665/67108864:ℚ) (9548908933217,9548908933223) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (64840759/67108864:ℚ) (9469644186624,9469644186631) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (43869239/67108864:ℚ) (5097820759380,5097820759406) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (39674935/67108864:ℚ) (4347210332567,4347210332594) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw291,pw532,![pw711,pw712,pw713,pw714]⟩

private def pw715 := cornerPower qLo qHi (16502071/16777216:ℚ) (9741317074028,9741317074033) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (16003785/16777216:ℚ) (9279246808918,9279246808926) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (12858057/16777216:ℚ) (6559431819396,6559431819418) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (11809481/16777216:ℚ) (5732057256420,5732057256444) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw262,pw532,![pw715,pw716,pw717,pw718]⟩

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_leaf box_111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt177 pt180 pt178 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def pw719 := cornerPower qLo qHi (33875753/33554432:ℚ) (10152202327707,10152202327711) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (33233111/33554432:ℚ) (9848647884628,9848647884632) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (24844503/33554432:ℚ) (6210568594985,6210568595008) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw262,pw0,![pw719,pw720,pw721,pw721]⟩

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_leaf box_111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt179 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw722 := cornerPower qLo qHi (3907615/4194304:ℚ) (8938514656146,8938514656156) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (3694561/4194304:ℚ) (8178491771198,8178491771212) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (3432417/4194304:ℚ) (7278022368821,7278022368839) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (2645985/4194304:ℚ) (4818285697582,4818285697609) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw262,pw545,![pw722,pw723,pw724,pw725]⟩

private def pw726 := cornerPower qLo qHi (63347459/67108864:ℚ) (9126318026638,9126318026647) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (58287357/67108864:ℚ) (7998186729759,7998186729774) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (62481661/67108864:ℚ) (8929411959369,8929411959379) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (49898749/67108864:ℚ) (6252170484527,6252170484550) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw308,pw545,![pw726,pw727,pw728,pw729]⟩

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt183 pt174 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw730 := cornerPower qLo qHi (65090681/67108864:ℚ) (9527560126846,9527560126852) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (60738439/67108864:ℚ) (8537787681799,8537787681811) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (52349831/67108864:ℚ) (6745880578509,6745880578530) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw308,pw308,![pw730,pw731,pw731,pw732]⟩

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_leaf box_111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt183 pt178 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw733 := cornerPower qLo qHi (32086539/33554432:ℚ) (9315558696340,9315558696347) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (28730869/33554432:ℚ) (7819369518806,7819369518822) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (35022325/33554432:ℚ) (10702186333326,10702186333334) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw0,pw545,![pw733,pw734,pw735,pw734]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt184 pt176 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw736 := cornerPower qLo qHi (16479075/16777216:ℚ) (9719810390713,9719810390718) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (14978205/16777216:ℚ) (8354578577663,8354578577676) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (17075357/16777216:ℚ) (10283117516743,10283117516748) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw0,pw308,![pw736,pw737,pw738,pw737]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt184 pt185 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw739 := cornerPower qLo qHi (66833903/67108864:ℚ) (9935138176881,9935138176885) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (63189521/67108864:ℚ) (9090280489220,9090280489229) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (58995217/67108864:ℚ) (8152684011201,8152684011215) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (54800913/67108864:ℚ) (7253303196497,7253303196516) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw308,pw532,![pw739,pw740,pw741,pw742]⟩

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_leaf box_111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt178 pt181 pt185 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw743 := cornerPower qLo qHi (68577125/67108864:ℚ) (10348983045754,10348983045759) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (65640603/67108864:ℚ) (9655455124361,9655455124366) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (57251995/67108864:ℚ) (7774180250102,7774180250118) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw308,pw0,![pw743,pw744,pw745,pw745]⟩

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_leaf box_111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt182 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw746 := cornerPower qLo qHi (33829761/33554432:ℚ) (10130364970793,10130364970797) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (31181951/33554432:ℚ) (8902752958697,8902752958707) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (33279103/33554432:ℚ) (9870259270621,9870259270625) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw0,pw532,![pw746,pw747,pw748,pw747]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_leaf box_111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt188 pt187 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw749 := cornerPower qLo qHi (134493425/134217728:ℚ) (10032576311925,10032576311929) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (125553423/134217728:ℚ) (8996336386531,8996336386540) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (117164815/134217728:ℚ) (8062451741096,8062451741111) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw532,pw532,![pw749,pw750,pw750,pw751]⟩

private def pw752 := cornerPower qLo qHi (137979869/134217728:ℚ) (10447895368858,10447895368864) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (130455587/134217728:ℚ) (9559389371734,9559389371740) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (122066979/134217728:ℚ) (8603616076124,8603616076136) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw532,pw0,![pw752,pw753,pw754,pw754]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt188 pt189 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def pw755 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw755,pw756,pw756,pw756]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt191 pt192 pt190 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 false check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)], ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)], ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)], ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)], ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)], ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)], ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)], ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)], ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)], ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox101Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)], ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)], ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)], ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)], ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)], ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)], ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)], ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)], ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)], ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaCompactBox101Chart2.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox101Chart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

