-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:29:46.315544+00:00
-- url     : https://prove2.me/submissions/0c0494c1-a469-49ed-b093-24c046802c24

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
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
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def pairedMomentResidual (q C t a b c : ℝ) : ℝ :=
  (1-C)*moment q c+moment q (a+b-c)-
    (1-C*t)*moment q a-(1-C*(1-t))*moment q b

theorem pairedMomentResidual_neg (q C t a b c : ℝ) :
    pairedMomentResidual q C t (-a) (-b) (-c)=pairedMomentResidual q C t a b c := by
  unfold pairedMomentResidual
  rw [show -a + -b - -c= -(a+b-c) by ring]
  simp only [moment,abs_neg]

/-- Two complementary interpolation points give one joint Jensen gap. -/
theorem pairedMomentResidual_le_jensen {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b) :
    pairedMomentResidual q C t a b c ≤
      C*(t-θ)*(moment q a-moment q b)-
        q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
  have H₀ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb hθ hθ₁
  have H₁ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb
    (sub_nonneg.mpr hθ₁) (sub_le_self 1 hθ)
  simp only [Real.one_rpow,mul_one,sub_sub_cancel] at H₀ H₁
  change q*(q-1)/2*θ*(1-θ)*(b-a)^2≤
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) at H₀
  rw [←hc] at H₀
  rw [show (1-θ)*a+θ*b=a+b-c by rw [hc]; ring] at H₁
  have H := add_le_add (mul_le_mul_of_nonneg_left H₀ (sub_nonneg.mpr hC)) H₁
  unfold pairedMomentResidual
  linarith only [H]

theorem pairedMomentResidual_nonpos_of_convex_wedge {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC₀ : 0≤C) (hC₁ : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b)
    (hw : (t≤θ ∧ |b|≤|a|) ∨ (θ≤t ∧ |a|≤|b|)) :
    pairedMomentResidual q C t a b c≤0 := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have gap : 0≤q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
    have hC₂ : 0≤2-C := by linarith only [hC₁]
    positivity
  have mismatch : C*(t-θ)*(moment q a-moment q b)≤0 := by
    rcases hw with ⟨ht,hm⟩ | ⟨ht,hm⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC₀ (sub_nonpos.mpr ht))
        (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hm hq₀))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₀ (sub_nonneg.mpr ht))
        (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg a) hm hq₀))
  exact (pairedMomentResidual_le_jensen hq hq₂ hC₁ ha hb hθ hθ₁ hc).trans
    (sub_nonpos.mpr (mismatch.trans gap))

private theorem moment_abs_difference_le_sub {q a b : ℝ} (hq : 1<q)
    (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*|a-b| := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have bound (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : ‖q*signedMoment q z‖≤q := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hq₀]
    refine mul_le_of_le_one_right hq₀ ?_
    unfold signedMoment
    split
    · rename_i h
      rw [abs_of_nonneg (Real.rpow_nonneg h _)]
      exact Real.rpow_le_one h hz.2 (sub_nonneg.mpr hq.le)
    · rename_i h
      have hneg : 0≤-z := neg_nonneg.mpr (le_of_not_ge h)
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hneg _)]
      exact Real.rpow_le_one hneg (neg_le.mp hz.1) (sub_nonneg.mpr hq.le)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_moment hq z).hasDerivWithinAt) bound (convex_Icc (-1:ℝ) 1)
    (abs_le.mp hb) (abs_le.mp ha)

theorem moment_abs_difference_le {q a b : ℝ} (hq : 1<q) (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*min |a-b| |a+b| := by
  rw [mul_min_of_nonneg _ _ (zero_lt_one.trans hq).le]
  refine le_min (moment_abs_difference_le_sub hq ha hb) ?_
  simpa only [moment,abs_neg,sub_neg_eq_add] using
    (moment_abs_difference_le_sub hq ha (show |-b|≤1 by simpa only [abs_neg] using hb))

private theorem capped_product_le {C Cmax q δ s m g : ℝ} (hC : 0≤C) (hCmax : C≤Cmax)
    (hq : 0≤q) (hm : 0≤m) (hm' : m≤q*δ) (hg : 0≤g) (hs : Cmax*s*δ≤g) :
    C*s*m≤q*g := by
  by_cases hsign : 0≤s
  · calc
      _ ≤ (Cmax*s)*m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hsign) hm
      _ ≤ (Cmax*s)*(q*δ) :=
        mul_le_mul_of_nonneg_left hm' (mul_nonneg (hC.trans hCmax) hsign)
      _ = q*(Cmax*s*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hq
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_ge hsign)) hm).trans (mul_nonneg hq hg)

/-- Certify the fixed center with rational data for the two possible signs of the mismatch. -/
theorem pairedMomentResidual_nonpos_of_order {q C Cmax t tLo tHi a b c κ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : 0≤C) (hCmax : C≤Cmax) (hC₁ : Cmax≤1)
    (ha : |a|≤1) (hb : |b|≤1) (hbc : b≤c) (hca : c≤a)
    (htLo : tLo≤t) (htHi : t≤tHi) (hκ : 0≤κ) (hκq : κ≤q-1)
    (hFirst : 0<a+b →
      Cmax*(tHi*(a-b)-(c-b))≤(2-Cmax)*κ/2*(c-b)*(a-c))
    (hSecond : a+b<0 →
      Cmax*((c-b)-tLo*(a-b))≤(2-Cmax)*κ/2*(c-b)*(a-c)) :
    pairedMomentResidual q C t a b c≤0 := by
  rcases (hbc.trans hca).eq_or_lt with hab | hab
  · have hc := le_antisymm hca (hab ▸ hbc)
    subst a
    subst c
    rw [pairedMomentResidual,add_sub_cancel_right]
    ring_nf <;> exact le_rfl
  let δ := a-b
  let θ := (c-b)/δ
  let g := (2-Cmax)*κ/2*(c-b)*(a-c)
  have hδ : 0<δ := sub_pos.mpr hab
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr hbc) hδ.le
  have hθ₁ : θ≤1 := (div_le_one hδ).mpr (sub_le_sub_right hca b)
  have hθδ : θ*δ=c-b := div_mul_cancel₀ _ hδ.ne'
  have hc : c=θ*a+(1-θ)*b := by
    calc
      c = b+(c-b) := by ring
      _ = b+θ*δ := by rw [hθδ]
      _ = _ := by dsimp only [δ]; ring
  have hv : (1-θ)*δ=a-c := by
    calc
      _ = δ-θ*δ := by ring
      _ = _ := by rw [hθδ]; dsimp only [δ]; ring
  have hdist : θ*(1-θ)*(a-b)^2=(c-b)*(a-c) := by
    change θ*(1-θ)*δ^2=_
    rw [show θ*(1-θ)*δ^2=(θ*δ)*((1-θ)*δ) by ring,hθδ,hv]
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have hdelta : |moment q a-moment q b|≤q*δ := by
    simpa only [δ,abs_of_pos (sub_pos.mpr hab)] using moment_abs_difference_le_sub hq ha hb
  have hCmax₀ := hC.trans hCmax
  have hg : 0≤g := by
    dsimp only [g]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hC₁]) hκ)
      (by norm_num)) (sub_nonneg.mpr hbc)) (sub_nonneg.mpr hca)
  have hmismatch : C*(t-θ)*(moment q a-moment q b)≤q*g := by
    rcases lt_trichotomy 0 (a+b) with hsign | hsign | hsign
    · have hmag : |b|≤|a| := abs_le.mpr
        ⟨(neg_le_neg (le_abs_self a)).trans (by linarith only [hsign]),
          hab.le.trans (le_abs_self a)⟩
      have hm : 0≤moment q a-moment q b :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hmag hq₀)
      have hs : Cmax*(t-θ)*δ≤g := by
        calc
          _ = Cmax*(t*δ-(c-b)) := by
            rw [mul_assoc,show (t-θ)*δ=t*δ-θ*δ by ring,hθδ]
          _ ≤ Cmax*(tHi*δ-(c-b)) := by gcongr
          _ ≤ _ := hFirst hsign
      exact capped_product_le hC hCmax hq₀ hm (by simpa only [abs_of_nonneg hm] using hdelta) hg hs
    · have hs : a= -b := by linarith only [hsign]
      have hm : moment q a=moment q b := by simp only [hs,moment,abs_neg]
      simpa only [hm,sub_self,mul_zero] using mul_nonneg hq₀ hg
    · have hmag : |a|≤|b| := abs_le.mpr
        ⟨(neg_abs_le b).trans hab.le,(show a≤ -b by linarith only [hsign]).trans (neg_le_abs b)⟩
      have hm : 0≤moment q b-moment q a :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hmag hq₀)
      have hm' : moment q b-moment q a≤q*δ := by
        have E : moment q a-moment q b= -(moment q b-moment q a) := by ring
        simpa only [E,abs_neg,abs_of_nonneg hm] using hdelta
      have hs : Cmax*(θ-t)*δ≤g := by
        calc
          _ = Cmax*((c-b)-t*δ) := by
            rw [mul_assoc,show (θ-t)*δ=θ*δ-t*δ by ring,hθδ]
          _ ≤ Cmax*((c-b)-tLo*δ) := by gcongr
          _ ≤ _ := hSecond hsign
      calc
        _ = C*(θ-t)*(moment q b-moment q a) := by ring
        _ ≤ _ := capped_product_le hC hCmax hq₀ hm hm' hg hs
  have hbudget : q*g≤q*(q-1)*(2-C)/2*((c-b)*(a-c)) := by
    dsimp only [g]
    have hscale : (2-Cmax)*κ≤(2-C)*(q-1) :=
      mul_le_mul (by linarith only [hCmax]) hκq hκ (by linarith only [hCmax,hC₁])
    have hprod := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hca)
    calc
      _ = q*((2-Cmax)*κ/2*((c-b)*(a-c))) := by ring
      _ ≤ q*((2-C)*(q-1)/2*((c-b)*(a-c))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hscale (by norm_num)) hprod) hq₀
      _ = _ := by ring
  have H := pairedMomentResidual_le_jensen (t:=t) hq hq₂ (hCmax.trans hC₁) ha hb hθ hθ₁ hc
  rw [hdist] at H
  exact H.trans (sub_nonpos.mpr (hmismatch.trans hbudget))

def pairedQuadratic (α β γ η ζ a b c : ℝ) : ℝ :=
  α*(c-b)*(a-c)+β*a+γ*b+η*c+ζ

private theorem concaveOn_pairedQuadratic_left (α β γ η ζ b c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun a => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_right (α β γ η ζ a c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun b => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_middle (α β γ η ζ a b l h : ℝ) (hα : 0≤α) :
    ConcaveOn ℝ (Icc l h) (fun c => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t hs ht hst
  simp only [smul_eq_mul]
  calc
    _ ≤ s*pairedQuadratic α β γ η ζ a b x+t*pairedQuadratic α β γ η ζ a b y+
          α*s*t*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = _ := by
      simp only [pairedQuadratic]
      rw [show t=1-s by linarith only [hst]]
      ring

private theorem nonneg_of_interval_endpoints {f : ℝ → ℝ} {l h x : ℝ}
    (hc : ConcaveOn ℝ (Icc l h) f) (hx : x∈Icc l h) (hl : 0≤f l) (hh : 0≤f h) :
    0≤f x := by
  have hlo : l≤h := hx.1.trans hx.2
  exact (le_min hl hh).trans (hc.min_le_of_mem_Icc ⟨le_rfl,hlo⟩ ⟨hlo,le_rfl⟩ hx)

/-- A singleton interval fixes one ray coordinate, leaving four rectangle corners. -/
theorem pairedQuadratic_nonneg_of_corners {α β γ η ζ a b c aLo aHi bLo bHi cLo cHi : ℝ}
    (hα : 0≤α) (ha : a∈Icc aLo aHi) (hb : b∈Icc bLo bHi) (hc : c∈Icc cLo cHi)
    (corners : ∀ x y z : ℝ, (x=aLo ∨ x=aHi) → (y=bLo ∨ y=bHi) → (z=cLo ∨ z=cHi) →
      0≤pairedQuadratic α β γ η ζ x y z) :
    0≤pairedQuadratic α β γ η ζ a b c := by
  have alongC (x y : ℝ) (hx : x=aLo ∨ x=aHi) (hy : y=bLo ∨ y=bHi) :
      0≤pairedQuadratic α β γ η ζ x y c :=
    nonneg_of_interval_endpoints (f:=fun z => pairedQuadratic α β γ η ζ x y z)
      (concaveOn_pairedQuadratic_middle α β γ η ζ x y cLo cHi hα) hc
      (corners x y cLo hx hy (Or.inl rfl)) (corners x y cHi hx hy (Or.inr rfl))
  have alongB (x : ℝ) (hx : x=aLo ∨ x=aHi) :
      0≤pairedQuadratic α β γ η ζ x b c :=
    nonneg_of_interval_endpoints (f:=fun y => pairedQuadratic α β γ η ζ x y c)
      (concaveOn_pairedQuadratic_right α β γ η ζ x c bLo bHi) hb
      (alongC x bLo hx (Or.inl rfl)) (alongC x bHi hx (Or.inr rfl))
  exact nonneg_of_interval_endpoints (f:=fun x => pairedQuadratic α β γ η ζ x b c)
    (concaveOn_pairedQuadratic_left α β γ η ζ b c aLo aHi) ha
    (alongB aLo (Or.inl rfl)) (alongB aHi (Or.inr rfl))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def pairedRayCoordinates (omitted : Fin 3) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![z 1, -z 2, -z 0], ![z 0, -z 2, -z 1], ![z 0, z 1, z 2]] omitted

def pairedRayIndex (omitted : Fin 3) : Fin 3 → Fin 3 :=
  ![![1, 2, 0], ![0, 2, 1], ![0, 1, 2]] omitted

theorem pairedRay_magnitude (omitted j : Fin 3) (z : Fin 3 → ℝ) :
    |pairedRayCoordinates omitted z j| = |z (pairedRayIndex omitted j)| := by
  fin_cases omitted <;> fin_cases j <;>
    simp [pairedRayCoordinates, pairedRayIndex, Matrix.cons_val_two]

theorem omitted_residual_eq_paired {q C t : ℝ} (z beta : Fin 3 → ℝ) (omitted : Fin 3)
    (hsum : (∑ j, beta j) = 1)
    (hC : C = 1 + beta (pairedRayIndex omitted 2))
    (ht : C * t = 1 - beta (pairedRayIndex omitted 0)) :
    moment q (z 2 - z 0 - z 1) - (∑ j, beta j * moment q (z j)) =
      let w := pairedRayCoordinates omitted z
      pairedMomentResidual q C t (w 0) (w 1) (w 2) := by
  let w := pairedRayCoordinates omitted z
  let b := fun j => beta (pairedRayIndex omitted j)
  change _ = pairedMomentResidual q C t (w 0) (w 1) (w 2)
  have hsum' : b 0 + b 1 + b 2 = 1 := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;>
      linarith only [hsum]
  have hraw : w 0 + w 1 - w 2 = -(z 2 - z 0 - z 1) := by
    fin_cases omitted <;> simp [w, pairedRayCoordinates, Matrix.cons_val_two] <;> ring
  have hm (j : Fin 3) : moment q (w j) = moment q (z (pairedRayIndex omitted j)) := by
    unfold moment
    rw [pairedRay_magnitude]
  have hsumMoment :
      b 0 * moment q (w 0) + b 1 * moment q (w 1) + b 2 * moment q (w 2) =
        ∑ j, beta j * moment q (z j) := by
    rw [hm, hm, hm, Fin.sum_univ_three]
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;> ring
  have hFirst : 1 - C * t = b 0 := by linarith only [ht]
  have hSecond : 1 - C * (1 - t) = b 1 := by
    rw [mul_sub, mul_one]
    linarith only [hC, ht, hsum']
  have hThird : 1 - C = - b 2 := by linarith only [hC]
  unfold pairedMomentResidual
  rw [hraw, moment_even, hFirst, hSecond, hThird, ← hsumMoment]
  ring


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

namespace HlawkaSchatten.Threshold

private def reflectRayInterval (r : RatInterval) : RatInterval := ⟨-r.hi, -r.lo⟩

private theorem reflectRayInterval_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    (reflectRayInterval r).Contains (-x) := by
  unfold reflectRayInterval RatInterval.Contains
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private def pairedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3) : Fin 3 → RatInterval :=
  ![![r 1, reflectRayInterval (r 2), reflectRayInterval (r 0)],
    ![r 0, reflectRayInterval (r 2), reflectRayInterval (r 1)], ![r 0, r 1, r 2]] omitted

private theorem pairedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted j : Fin 3) :
    (pairedRayBox r omitted j).Contains (pairedRayCoordinates omitted z j) := by
  fin_cases omitted <;> fin_cases j <;>
    first | exact h _ | exact reflectRayInterval_contains (h _)

private def orientedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : RatInterval :=
  if reverse then reflectRayInterval (pairedRayBox r omitted j) else pairedRayBox r omitted j

private def orientedRayCoordinates (z : Fin 3 → ℝ) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : ℝ :=
  if reverse then -(pairedRayCoordinates omitted z j) else pairedRayCoordinates omitted z j

private theorem orientedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted : Fin 3) (reverse : Bool) (j : Fin 3) :
    (orientedRayBox r omitted reverse j).Contains (orientedRayCoordinates z omitted reverse j) := by
  cases reverse
  · exact pairedRayBox_contains h omitted j
  · exact reflectRayInterval_contains (pairedRayBox_contains h omitted j)

private def rayIntervalEndpoint (r : RatInterval) (i : Fin 2) : ℚ := ![r.lo, r.hi] i

private def rationalPairedCorners (r : Fin 3 → RatInterval) (α β γ η : ℚ) : Prop :=
  ∀ i j k : Fin 2, let a := rayIntervalEndpoint (r 0) i
                  let b := rayIntervalEndpoint (r 1) j
                  let c := rayIntervalEndpoint (r 2) k
                  0 ≤ α * (c-b) * (a-c) + β*a + γ*b + η*c

private instance (r : Fin 3 → RatInterval) (α β γ η : ℚ) :
    Decidable (rationalPairedCorners r α β γ η) := by
  unfold rationalPairedCorners
  infer_instance

private theorem rationalPairedCorners_nonneg {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    {α β γ η : ℚ} (hα : 0 ≤ α) (contains : ∀ j, (r j).Contains (z j))
    (proof : rationalPairedCorners r α β γ η) :
    0 ≤ pairedQuadratic (α : ℝ) (β : ℝ) (γ : ℝ) (η : ℝ) 0 (z 0) (z 1) (z 2) := by
  refine pairedQuadratic_nonneg_of_corners (by exact_mod_cast hα) (contains 0) (contains 1) (contains 2) ?_
  intro a b c ha hb hc
  rcases ha with h | h <;> rcases hb with i | i <;> rcases hc with j | j <;>
    rw [h, i, j] <;> simp only [pairedQuadratic, add_zero]
  all_goals first
    | exact_mod_cast proof 0 0 0
    | exact_mod_cast proof 0 0 1
    | exact_mod_cast proof 0 1 0
    | exact_mod_cast proof 0 1 1
    | exact_mod_cast proof 1 0 0
    | exact_mod_cast proof 1 0 1
    | exact_mod_cast proof 1 1 0
    | exact_mod_cast proof 1 1 1

private def pairedTransfer (p : RayProfile) (omitted : Fin 3) : ℚ :=
  1 + p.omittedBeta (pairedRayIndex omitted 2)

private def pairedBlend (p : RayProfile) (omitted : Fin 3) : ℚ :=
  (1 - p.omittedBeta (pairedRayIndex omitted 0)) / pairedTransfer p omitted

private def quadraticOmittedValid (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Prop :=
  let box := orientedRayBox (monotoneRayBounds r main) omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  let α := (2-C)*(29/100)
  0 < C ∧ C ≤ 1 ∧ (∑ j, p.omittedBeta j)=1 ∧
    (∀ j, maximumMagnitude (box j) ≤ 1) ∧
    (box 1).hi ≤ (box 2).lo ∧ (box 2).hi ≤ (box 0).lo ∧
    (0 < (box 0).hi + (box 1).hi → rationalPairedCorners box α (-C*t) (C*(t-1)) C) ∧
    ((box 0).lo + (box 1).lo < 0 → rationalPairedCorners box α (C*t) (C*(1-t)) (-C))

private instance (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Decidable (quadraticOmittedValid r main p omitted reverse) := by
  unfold quadraticOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_quadratic_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {omitted : Fin 3} {reverse : Bool} (hq : 1 < q) (hq' : q ≤ 2)
    (hκ : 29 / 50 ≤ q-1) (valid : quadraticOmittedValid r main p omitted reverse)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  let box := orientedRayBox ranges omitted reverse
  let u := orientedRayCoordinates z omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  change moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have orig (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have contained (j : Fin 3) : (box j).Contains (u j) := orientedRayBox_contains orig omitted reverse j
  have hC : 0 < C := valid.1
  have hC₁ : C ≤ 1 := valid.2.1
  have hα : 0 ≤ (2-C)*(29/100) := by
    have hn : 0 ≤ 2-C := by linarith only [hC₁]
    positivity
  have hunit (j : Fin 3) : |u j| ≤ 1 :=
    (magnitude_contains (contained j)).2.2.trans (by exact_mod_cast valid.2.2.2.1 j)
  have hb : u 1 ≤ u 2 := (contained 1).2.trans
    ((show ((box 1).hi:ℝ) ≤ (box 2).lo by exact_mod_cast valid.2.2.2.2.1).trans (contained 2).1)
  have hc : u 2 ≤ u 0 := (contained 2).2.trans
    ((show ((box 2).hi:ℝ) ≤ (box 0).lo by exact_mod_cast valid.2.2.2.2.2.1).trans (contained 0).1)
  have first (h : 0 < u 0+u 1) :
      (C:ℝ)*((t:ℝ)*(u 0-u 1)-(u 2-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have upper : 0 < (box 0).hi+(box 1).hi := by
      exact_mod_cast (show (0:ℝ) < ((box 0).hi:ℝ)+(box 1).hi by
        linarith only [h,(contained 0).2,(contained 1).2])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.1 upper)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have second (h : u 0+u 1 < 0) :
      (C:ℝ)*((u 2-u 1)-(t:ℝ)*(u 0-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have lower : (box 0).lo+(box 1).lo < 0 := by
      exact_mod_cast (show ((box 0).lo:ℝ)+(box 1).lo < (0:ℝ) by
        linarith only [h,(contained 0).1,(contained 1).1])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.2 lower)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have done := pairedMomentResidual_nonpos_of_order hq hq'
    (show (0:ℝ) ≤ C by exact_mod_cast hC.le) (le_refl (C:ℝ))
    (show (C:ℝ) ≤ 1 by exact_mod_cast hC₁) (hunit 0) (hunit 1) hb hc
    (le_refl (t:ℝ)) (le_refl (t:ℝ)) (by norm_num) hκ first second
  have ht : C*t = 1-p.omittedBeta (pairedRayIndex omitted 0) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hC.ne'
  have identity := omitted_residual_eq_paired (q:=q) (C:=(C:ℝ)) (t:=(t:ℝ))
    z (fun j => (p.omittedBeta j : ℝ)) omitted
    (by exact_mod_cast valid.2.2.1)
    (by exact_mod_cast (rfl : C=1+p.omittedBeta (pairedRayIndex omitted 2)))
    (by exact_mod_cast ht)
  rw [identity]
  cases reverse
  · exact done
  · simpa [u, orientedRayCoordinates, pairedMomentResidual_neg] using done

theorem adaptiveCornerCheck_omitted_mixed {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p ∨
      ∃ omitted : Fin 3, ∃ reverse : Bool, quadraticOmittedValid r main p omitted reverse)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric | ⟨omitted, reverse, quadratic⟩
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)
  · exact Or.inr (omitted_residual_nonpos_of_quadratic_box (by linarith only [hq]) (by linarith only [hq'])
      (by linarith only [hq]) quadratic hx hy)

end HlawkaSchatten.Threshold






open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaLowerHigh3QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/40:ℚ), (11/40:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (1089/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(459557793/1048576000:ℚ), (2354357963/8388608000:ℚ), (2357787693/8388608000:ℚ)]⟩,
  ⟨![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)]⟩,
  ⟨![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(919343181/2097152000:ℚ), (306886899/838860800:ℚ), (821183143/4194304000:ℚ)]⟩,
  ⟨![(25/99:ℚ), (25/99:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ)]⟩,
  ⟨![(1/4:ℚ), (1/4:ℚ), (49/100:ℚ), (1/100:ℚ)],![(25310971/52428800:ℚ), (108385573/419430400:ℚ), (108557059/419430400:ℚ)]⟩,
  ⟨![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)]⟩,
  ⟨![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)],![(809971751/1677721600:ℚ), (122776771/335544320:ℚ), (126932997/838860800:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (273435/1048576:ℚ) (1187913402737,1187913402757) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (775141/1048576:ℚ) (6194731418785,6194731418808) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1322011/1048576:ℚ) (14437864037833,14437864037872) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (19173941/33554432:ℚ) (4119012249083,4119012249111) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (14380491/33554432:ℚ) (2610787702193,2610787702219) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2396725/33554432:ℚ) (152554231128,152554231135) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (35951157/33554432:ℚ) (11155529776958,11155529776969) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-2035413/8388608:ℚ), (2794603/16777216:ℚ), (-6410373/8388608:ℚ)]

private def mixed_000 : ℚ := (-162709/524288:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (15841655/33554432:ℚ) (3043564556874,3043564556902) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (935561/33554432:ℚ) (34347411605,34347411609) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (49396087/33554432:ℚ) (18457922189855,18457922189934) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (11336705/16777216:ℚ) (5372630819297,5372630819323) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (2948097/16777216:ℚ) (635434787727,635434787741) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5440511/16777216:ℚ) (1678132382946,1678132382970) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (19725313/16777216:ℚ) (12924960225952,12924960225978) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2872713/8388608:ℚ), (1657485/8388608:ℚ), (-12627317/16777216:ℚ)]

private def mixed_0010 : ℚ := (328965/1048576:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (18872611/33554432:ℚ) (4016885894358,4016885894386) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2095395/33554432:ℚ) (123292893735,123292893742) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6293213/33554432:ℚ) (704573788444,704573788460) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44038435/33554432:ℚ) (15387055450288,15387055450336) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (12689747/16777216:ℚ) (6423865798851,6423865798873) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (4087469/16777216:ℚ) (1066589490126,1066589490145) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (106835/16777216:ℚ) (3306833260,3306833263) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16884051/16777216:ℚ) (10101116039963,10101116039967) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-2011249/4194304:ℚ), (-161609/1048576:ℚ), (-14807831/16777216:ℚ)]

private def mixed_00110 : ℚ := (-3174597/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (23842745/33554432:ℚ) (5818374203229,5818374203253) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1323079/33554432:ℚ) (59491173049,59491173054) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (40619961/33554432:ℚ) (13537404957641,13537404957672) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (6673549/8388608:ℚ) (6959224486362,6959224486382) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (382093/8388608:ℚ) (74772139608,74772139613) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (1715059/8388608:ℚ) (807810843023,807810843039) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (8770701/8388608:ℚ) (10731493266353,10731493266361) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2292201/4194304:ℚ), (86759/2097152:ℚ), (-6968883/8388608:ℚ)]

private def mixed_001110 : ℚ := (237337/262144:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def pw59 := cornerPower qLo qHi (15928409/16777216:ℚ) (9210072786696,9210072786704) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (848807/16777216:ℚ) (88314039583,88314039589) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw59,pw60,pw60,pw59]⟩

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(-570755/1048576:ℚ), (-484159/2097152:ℚ), (-7539801/8388608:ℚ)]

private def mixed_001111 : ℚ := (-3625873/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw43,pw46,pw62] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw63 := cornerPower qLo qHi (834739/2097152:ℚ) (2322145692011,2322145692037) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (2310989/2097152:ℚ) (11663654597732,11663654597747) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (1883315/2097152:ℚ) (8432789236829,8432789236841) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw63,pw64,pw63,pw65]⟩

private def pw66 := cornerPower qLo qHi (1484575/2097152:ℚ) (5783778022050,5783778022074) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1661153/2097152:ℚ) (6911457809738,6911457809758) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (435999/2097152:ℚ) (829519655174,829519655191) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw66,pw67,pw68,pw66]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-2035413/8388608:ℚ), (1917997/4194304:ℚ), (-6410373/8388608:ℚ)]

private def mixed_0100 : ℚ := (26645/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw70,pw71,pw72] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw73 := cornerPower qLo qHi (18375403/33554432:ℚ) (3850451624063,3850451624090) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (48733461/33554432:ℚ) (18067020785055,18067020785130) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw73,pw74,pw73,pw73]⟩

private def pw75 := cornerPower qLo qHi (28210837/33554432:ℚ) (7596237974099,7596237974116) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (38898027/33554432:ℚ) (12639189319734,12639189319757) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (11433621/33554432:ℚ) (1815203272440,1815203272464) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw75,pw76,pw77,pw77]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-1285355/4194304:ℚ), (4492913/8388608:ℚ), (-13477665/16777216:ℚ)]

private def mixed_0101 : ℚ := (280971/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw79,pw80,pw81] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def pw82 := cornerPower qLo qHi (29183341/33554432:ℚ) (8015445865759,8015445865774) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (21148307/33554432:ℚ) (4811226195234,4811226195261) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (4017517/33554432:ℚ) (345934582229,345934582240) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (20794733/33554432:ℚ) (4684360081220,4684360081247) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(-2011249/4194304:ℚ), (5360173/8388608:ℚ), (-14807831/16777216:ℚ)]

private def mixed_01100 : ℚ := (193853/524288:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 2 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt13 pt8 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw55,pw46,pw87] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw88 := cornerPower qLo qHi (13598299/16777216:ℚ) (7167958056471,7167958056490) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (7373221/16777216:ℚ) (2716871499171,2716871499198) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1015387/16777216:ℚ) (117320992012,117320992019) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw88,pw89,pw90,pw88]⟩

private def pw91 := cornerPower qLo qHi (29064959/33554432:ℚ) (7963972629268,7963972629283) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (4489473/33554432:ℚ) (412523630753,412523630765) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (295169/33554432:ℚ) (5518558330,5518558334) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33259263/33554432:ℚ) (9860934420327,9860934420331) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (30254427/33554432:ℚ) (8486694426380,8486694426393) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (11688613/33554432:ℚ) (1879783870870,1879783870894) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (894299/33554432:ℚ) (31977580927,31977580932) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (26060123/33554432:ℚ) (6699050153576,6699050153597) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw100.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(-1588313/2097152:ℚ), (454059/524288:ℚ), (-1996651/2097152:ℚ)]

private def mixed_0110100 : ℚ := (156909/131072:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw101,pw102,pw103] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw104 := cornerPower qLo qHi (7389635/8388608:ℚ) (8179391736072,8179391736086) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (2047549/8388608:ℚ) (1069746430570,1069746430589) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (49603/8388608:ℚ) (2940459171,2940459174) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw104,pw105,pw106,pw104]⟩

private def pw107 := cornerPower qLo qHi (15289603/16777216:ℚ) (8631543592658,8631543592670) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1487613/16777216:ℚ) (214909204806,214909204814) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (439037/16777216:ℚ) (31062941267,31062941271) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (16338179/16777216:ℚ) (9588422929732,9588422929737) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw99,pw3,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (31452173/33554432:ℚ) (9025344020363,9025344020372) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (6296563/33554432:ℚ) (705168334437,705168334453) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (5107/33554432:ℚ) (8897590,8897593) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (29355021/33554432:ℚ) (8090310615237,8090310615252) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw99,pw42,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw102.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw99.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-465671/1048576:ℚ), (844799/2097152:ℚ), (-15316237/16777216:ℚ)]

private def mixed_011010100 : ℚ := (-189693/65536:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw43,pw117,pw118] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def pw119 := cornerPower qLo qHi (31094737/33554432:ℚ) (8863318972868,8863318972878) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4556847/33554432:ℚ) (422378774149,422378774161) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (362543/33554432:ℚ) (7644428197,7644428200) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw99,pw99,![pw119,pw120,pw121,pw119]⟩

private def pw122 := cornerPower qLo qHi (32752587/33554432:ℚ) (9623900092399,9623900092404) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2898997/33554432:ℚ) (206247651189,206247651197) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (801845/33554432:ℚ) (26898654533,26898654537) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (30655435/33554432:ℚ) (8665672147686,8665672147697) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw99,![pw122,pw123,pw124,pw125]⟩

private def gap11Cap : ℚ := 4*(pw115.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw115 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw115.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw115 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0110101010 : Fin 3 → ℚ := ![(-57259/262144:ℚ), (152807/1048576:ℚ), (-7539801/8388608:ℚ)]

private def mixed_0110101010 : ℚ := (-190119/32768:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt11 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw126,pw102,pw118] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw127 := cornerPower qLo qHi (8312227/8388608:ℚ) (9856068836123,9856068836127) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1124957/8388608:ℚ) (414032721477,414032721489) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (76381/8388608:ℚ) (5828540208,5828540211) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (7263651/8388608:ℚ) (7959476033166,7959476033181) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw127,pw128,pw129,pw130]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw102.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011 : Fin 3 → ℚ := ![(-470389/1048576:ℚ), (552255/1048576:ℚ), (-7739525/8388608:ℚ)]

private def mixed_0110101011 : ℚ := (-138885/65536:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 2 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw46,pw117,pw116] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw131 := cornerPower qLo qHi (31887905/33554432:ℚ) (9224321721253,9224321721261) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (10055135/33554432:ℚ) (1480781153036,1480781153058) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (430625/33554432:ℚ) (10041640091,10041640095) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (25596449/33554432:ℚ) (6511119803977,6511119803999) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw99,pw15,![pw131,pw132,pw133,pw134]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw100.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_011010110 : Fin 3 → ℚ := ![(-276303/262144:ℚ), (1921575/2097152:ℚ), (-16393013/16777216:ℚ)]

private def mixed_011010110 : ℚ := (260155/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt19 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw135,pw117,pw81] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def box_0110101110 : RayRectangle := box_011010111.half false false

private def pw136 := cornerPower qLo qHi (32394231/33554432:ℚ) (9457541581439,9457541581445) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (5354505/33554432:ℚ) (545426764732,545426764745) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (111625/33554432:ℚ) (1181629370,1181629373) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (29248503/33554432:ℚ) (8043830906097,8043830906112) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw115,pw42,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (8186337/8388608:ℚ) (9620528966372,9620528966377) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2299423/8388608:ℚ) (1285696601683,1285696601704) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (59873/8388608:ℚ) (3962261772,3962261776) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (6351329/8388608:ℚ) (6434227989275,6434227989297) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw115,pw15,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw117.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_0110101110 : Fin 3 → ℚ := ![(-502385/524288:ℚ), (915325/1048576:ℚ), (-16292571/16777216:ℚ)]

private def mixed_0110101110 : ℚ := (84615/65536:ℚ)

private def form_0110101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101110 mixed_0110101110

private theorem check_0110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101110) (cross:=mixed_0110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101110) (ps:=profiles) box_0110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw145,pw117,pw86] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0110101111 : RayRectangle := box_011010111.half false true

private theorem check_0110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_split box_011010111 false check_0110101110 check_0110101111

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw146 := cornerPower qLo qHi (32047811/33554432:ℚ) (9297744069672,9297744069679) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (18283837/33554432:ℚ) (3820085163921,3820085163949) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2687683/33554432:ℚ) (182932864629,182932864636) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (19464899/33554432:ℚ) (4218518473834,4218518473862) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw146,pw147,pw148,pw149]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_0110110 : Fin 3 → ℚ := ![(-288509/524288:ℚ), (2594279/4194304:ℚ), (-14935015/16777216:ℚ)]

private def mixed_0110110 : ℚ := (193359/524288:ℚ)

private def form_0110110 : CornerBilinear := cornerBilinearOf 2 shift_0110110 mixed_0110110

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110) (cross:=mixed_0110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110) (ps:=profiles) box_0110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt16 pt19 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw150,pw100,pw55] (by decide +kernel) (gx:=gap7Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def pw151 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3246461/4194304:ℚ) (6663054632036,6663054632057) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (4093571/4194304:ℚ) (9622028432621,9622028432627) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1149309/4194304:ℚ) (1284983272449,1284983272470) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2197885/4194304:ℚ) (3590644799894,3590644799921) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw7,pw151,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (31281899/33554432:ℚ) (8948024044941,8948024044950) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (27438357/33554432:ℚ) (7269211270199,7269211270217) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (6116075/33554432:ℚ) (673400657380,673400657395) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (14504683/33554432:ℚ) (2646614233214,2646614233241) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw151,![pw156,pw157,pw158,pw159]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100 : Fin 3 → ℚ := ![(-1475697/4194304:ℚ), (553919/1048576:ℚ), (-6939505/8388608:ℚ)]

private def mixed_011100 : ℚ := (59965/524288:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 2 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt30 pt16 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw118,pw19,pw69] (by decide +kernel) (gx:=gap3Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw160 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw160,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (13322467/16777216:ℚ) (6938880291899,6938880291919) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (4933859/16777216:ℚ) (1437274996703,1437274996725) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7649053/16777216:ℚ) (2879717685511,2879717685538) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (17516771/16777216:ℚ) (10707619636325,10707619636333) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(87769/1048576:ℚ), (1657485/8388608:ℚ), (-12627317/16777216:ℚ)]

private def mixed_10000 : ℚ := (16037/262144:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw167,pw150,pw47] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw168 := cornerPower qLo qHi (12365647/16777216:ℚ) (6165774430821,6165774430844) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (12800177/16777216:ℚ) (6512694277545,6512694277567) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (20754255/16777216:ℚ) (14009748234960,14009748234995) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw168,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (31111223/33554432:ℚ) (8870768198239,8870768198249) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (14334007/33554432:ℚ) (2597424536419,2597424536445) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (19220425/33554432:ℚ) (4134850671241,4134850671269) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw171,pw172,pw173,pw171]⟩

private def pw174 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-49087/4194304:ℚ), (1562883/8388608:ℚ), (-6113577/8388608:ℚ)]

private def mixed_10001 : ℚ := (111449/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw18,pw44,pw174] (by decide +kernel) (gx:=gap16Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw175 := cornerPower qLo qHi (30652807/33554432:ℚ) (8664494736293,8664494736304) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (5486983/33554432:ℚ) (566969492598,566969492612) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (11290233/33554432:ℚ) (1779255285644,1779255285668) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw175,pw176,pw177,pw175]⟩

private def pw178 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(124303/2097152:ℚ), (86759/2097152:ℚ), (-6968883/8388608:ℚ)]

private def mixed_100100 : ℚ := (12913/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw145,pw101,pw178] (by decide +kernel) (gx:=gap8Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw179 := cornerPower qLo qHi (29370451/33554432:ℚ) (8097051772764,8097051772779) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (10323/33554432:ℚ) (27145665,27145668) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (4183981/33554432:ℚ) (368926632318,368926632330) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (33564755/33554432:ℚ) (10004876565954,10004876565957) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (28458051/33554432:ℚ) (7702013450724,7702013450740) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (3292227/33554432:ℚ) (252316423434,252316423444) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (9290685/33554432:ℚ) (1306360367252,1306360367273) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (32652355/33554432:ℚ) (9577261888143,9577261888148) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (30868185/33554432:ℚ) (8761185291495,8761185291505) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1508057/33554432:ℚ) (73203035527,73203035532) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6880551/33554432:ℚ) (811605585187,811605585204) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw187,pw188,pw189,pw187]⟩

private def pw190 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(865539/2097152:ℚ), (-579103/2097152:ℚ), (-7634745/8388608:ℚ)]

private def mixed_10010100 : ℚ := (266121/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw100,pw19,pw190] (by decide +kernel) (gx:=gap10Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw191 := cornerPower qLo qHi (1929121/2097152:ℚ) (8760173593328,8760173593339) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (36959/2097152:ℚ) (16600413295,16600413298) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (168031/2097152:ℚ) (183020577161,183020577169) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2060193/2097152:ℚ) (9722118647253,9722118647258) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw99,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (14947993/16777216:ℚ) (8327884993873,8327884993886) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (267929/16777216:ℚ) (14200302666,14200302670) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2877799/16777216:ℚ) (611587360657,611587360671) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (15996569/16777216:ℚ) (9272616278789,9272616278797) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw99,pw42,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (31454075/33554432:ℚ) (9026209088457,9026209088467) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (3205/33554432:ℚ) (4251816,4251819) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4197509/33554432:ℚ) (370819033515,370819033526) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw99,pw99,![pw199,pw200,pw201,pw199]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(397833/1048576:ℚ), (-446909/1048576:ℚ), (-15584205/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (-15651/16384:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw117,pw56,pw103] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw202 := cornerPower qLo qHi (31238563/33554432:ℚ) (8928384753820,8928384753830) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (218717/33554432:ℚ) (3431485882,3431485886) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3364445/33554432:ℚ) (261144972262,261144972271) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (32287139/33554432:ℚ) (9408034618495,9408034618502) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw115,pw99,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (8100917/8388608:ℚ) (9461908755805,9461908755811) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (287691/8388608:ℚ) (47687503021,47687503026) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (549835/8388608:ℚ) (133126407271,133126407278) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (7838773/8388608:ℚ) (8981230275714,8981230275723) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw115,pw3,![pw206,pw207,pw208,pw209]⟩

private def gap18Cap : ℚ := 4*(pw144.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw144 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(-11281/262144:ℚ), (28847/524288:ℚ), (-7539801/8388608:ℚ)]

private def mixed_10010101010 : ℚ := (-174223/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt11 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw102,pw100,pw118] (by decide +kernel) (gx:=gap18Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw210 := cornerPower qLo qHi (16439821/16777216:ℚ) (9683139193242,9683139193247) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (337395/16777216:ℚ) (20463613921,20463613924) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1385971/16777216:ℚ) (192105541327,192105541335) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (15391245/16777216:ℚ) (8722666439893,8722666439904) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw99,pw3,![pw210,pw211,pw212,pw213]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw117.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011 : Fin 3 → ℚ := ![(24157/262144:ℚ), (143933/1048576:ℚ), (-7575239/8388608:ℚ)]

private def mixed_10010101011 : ℚ := (-130231/16384:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw126,pw61] (by decide +kernel) (gx:=gap19Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw214 := cornerPower qLo qHi (8018349/8388608:ℚ) (9309511591539,9309511591546) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (154029/8388608:ℚ) (17716036485,17716036488) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1418835/8388608:ℚ) (598125749187,598125749201) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (7494061/8388608:ℚ) (8363347539258,8363347539271) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw42,pw99,![pw214,pw215,pw216,pw217]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(782133/1048576:ℚ), (-862391/1048576:ℚ), (-15968505/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (176439/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt39 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw102,pw46,pw61] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw218 := cornerPower qLo qHi (32253509/33554432:ℚ) (9392507786388,9392507786395) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (252347/33554432:ℚ) (4304603181,4304603184) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3398075/33554432:ℚ) (265294323339,265294323349) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (31204933/33554432:ℚ) (8913155068874,8913155068884) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw99,pw115,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (16377279/16777216:ℚ) (9624818041829,9624818041835) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (124351/16777216:ℚ) (4206471522,4206471525) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2497089/16777216:ℚ) (488408160515,488408160528) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (14804415/16777216:ℚ) (8201459313806,8201459313820) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw42,pw115,![pw222,pw223,pw224,pw225]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(665799/1048576:ℚ), (-196709/262144:ℚ), (-7946475/8388608:ℚ)]

private def mixed_10010101110 : ℚ := (231/64:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw56,pw116] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def pw226 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (4065897/4194304:ℚ) (9519133293376,9519133293383) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (2665/4194304:ℚ) (85690763,85690766) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (521623/4194304:ℚ) (367390921625,367390921636) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3803753/4194304:ℚ) (8564897125805,8564897125817) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw226,pw115,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (16696509/16777216:ℚ) (9923862534452,9923862534456) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (80707/16777216:ℚ) (2120118519,2120118522) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (1653571/16777216:ℚ) (254130571446,254130571456) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (15123645/16777216:ℚ) (8483521541211,8483521541224) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw226,pw3,![pw231,pw232,pw233,pw234]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw102.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw144.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw144 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011110 : Fin 3 → ℚ := ![(341/16384:ℚ), (377573/524288:ℚ), (-7537837/8388608:ℚ)]

private def mixed_100101011110 : ℚ := (-239709/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt45 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw100,pw116] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def box_1001010111110 : RayRectangle := box_100101011111.half true false

private def pw235 := cornerPower qLo qHi (32997855/33554432:ℚ) (9738376125075,9738376125079) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (32289/33554432:ℚ) (165444020,165444023) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (3702305/33554432:ℚ) (303914027440,303914027450) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (30376415/33554432:ℚ) (8540994111945,8540994111957) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw226,pw144,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (16566463/16777216:ℚ) (9801632060597,9801632060601) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (51391/16777216:ℚ) (1036738520,1036738523) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2307905/16777216:ℚ) (431073858248,431073858260) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (14731455/16777216:ℚ) (8137489244868,8137489244882) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw42,pw144,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw243.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw245 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw245.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(60191/65536:ℚ), (-121367/65536:ℚ), (-8281519/8388608:ℚ)]

private def mixed_1001010111110 : ℚ := (92311/8192:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt48 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw126,pw116] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half true true

private def box_10010101111110 : RayRectangle := box_1001010111111.half true false

private def pw246 := cornerPower qLo qHi (16601799/16777216:ℚ) (9834789100526,9834789100530) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (44345/16777216:ℚ) (820662176,820662179) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1748281/16777216:ℚ) (277584112159,277584112169) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (15160007/16777216:ℚ) (8515872834051,8515872834064) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw226,pw244,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (33338233/33554432:ℚ) (9898069809149,9898069809152) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (45945/33554432:ℚ) (289361958,289361961) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4410503/33554432:ℚ) (401081972005,401081972017) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (29406073/33554432:ℚ) (8112622453448,8112622453463) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw42,pw244,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw255 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw255.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw255 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111110 : Fin 3 → ℚ := ![(390089/524288:ℚ), (-75979/131072:ℚ), (-2028691/2097152:ℚ)]

private def mixed_10010101111110 : ℚ := (109/1024:ℚ)

private def form_10010101111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101111110 mixed_10010101111110

private theorem check_10010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111110) (cross:=mixed_10010101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111110) (ps:=profiles) box_10010101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw126,pw81] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101111111 : RayRectangle := box_1001010111111.half true true

private def box_100101011111110 : RayRectangle := box_10010101111111.half false false

private def pw256 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33287803/33554432:ℚ) (9874349318553,9874349318557) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (4485/33554432:ℚ) (7242276,7242279) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (3936645/33554432:ℚ) (334962685614,334962685625) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (29879931/33554432:ℚ) (8320797659650,8320797659664) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw256,pw244,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (33511993/33554432:ℚ) (9979961116158,9979961116161) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (42439/33554432:ℚ) (255154271,255154274) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (3712455/33554432:ℚ) (305235662505,305235662516) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (29841977/33554432:ℚ) (8304052067457,8304052067470) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw256,pw3,![pw261,pw262,pw263,pw264]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (7/64:ℚ) pw243.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw254.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw254 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011111110 : Fin 3 → ℚ := ![(143169/262144:ℚ), (587/512:ℚ), (-62117/65536:ℚ)]

private def mixed_100101011111110 : ℚ := (-17385/1024:ℚ)

private def form_100101011111110 : CornerBilinear := cornerBilinearOf 2 shift_100101011111110 mixed_100101011111110

private theorem check_100101011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011111110) (cross:=mixed_100101011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011111110) (ps:=profiles) box_100101011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt50 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw100,pw81] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_100101011111111 : RayRectangle := box_10010101111111.half false true

private theorem check_100101011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101011111111) (main:=2) ![(30399/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111111 :=
  adaptiveCornerCheck_split box_10010101111111 false check_100101011111110 check_100101011111111

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_split box_1001010111111 true check_10010101111110 check_10010101111111

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 true check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 false check_100101011110 check_100101011111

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

private def pw265 := cornerPower qLo qHi (16311283/16777216:ℚ) (9563417114630,9563417114635) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (1631219/16777216:ℚ) (248707494311,248707494320) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4660237/16777216:ℚ) (1313005399348,1313005399369) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (14214131/16777216:ℚ) (7689239035396,7689239035413) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw265,pw266,pw267,pw268]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(391573/1048576:ℚ), (-753357/2097152:ℚ), (-15187097/16777216:ℚ)]

private def mixed_10010110 : ℚ := (440375/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt36 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw56,pw57,pw118] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw269 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (31725641/33554432:ℚ) (9150036517437,9150036517446) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2365513/33554432:ℚ) (149417435052,149417435060) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (8120247/33554432:ℚ) (1055302028896,1055302028915) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (29628489/33554432:ℚ) (8210091774795,8210091774809) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw269,pw42,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (16419229/16777216:ℚ) (9663922553447,9663922553452) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (690589/16777216:ℚ) (63684548717,63684548722) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (3503715/16777216:ℚ) (835454063996,835454064013) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (14322077/16777216:ℚ) (7781996989876,7781996989892) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw269,pw99,![pw274,pw275,pw276,pw277]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw100.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(93977/262144:ℚ), (-341423/1048576:ℚ), (-15156055/16777216:ℚ)]

private def mixed_1001011100 : ℚ := (46197/32768:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt46 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw243,pw43,pw116] (by decide +kernel) (gx:=gap27Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private def box_10010111010 : RayRectangle := box_1001011101.half true false

private def pw278 := cornerPower qLo qHi (32270899/33554432:ℚ) (9400535495791,9400535495798) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1862195/33554432:ℚ) (102264143001,102264143007) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (7574989/33554432:ℚ) (945216165396,945216165414) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (29125171/33554432:ℚ) (7990137890733,7990137890748) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw269,pw226,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (33143463/33554432:ℚ) (9806573061909,9806573061913) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (2734759/33554432:ℚ) (188037280991,188037280999) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (8799577/33554432:ℚ) (1198616263641,1198616263661) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (27900583/33554432:ℚ) (7464255088416,7464255088433) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw226,![pw282,pw283,pw284,pw285]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw243.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111010 : Fin 3 → ℚ := ![(249095/1048576:ℚ), (-94053/524288:ℚ), (-7365507/8388608:ℚ)]

private def mixed_10010111010 : ℚ := (24361/32768:ℚ)

private def form_10010111010 : CornerBilinear := cornerBilinearOf 2 shift_10010111010 mixed_10010111010

private theorem check_10010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111010) (cross:=mixed_10010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111010) (ps:=profiles) box_10010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt57 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw100,pw19,pw81] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_10010111011 : RayRectangle := box_1001011101.half true true

private def box_100101110110 : RayRectangle := box_10010111011.half false false

private def pw286 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (32702121/33554432:ℚ) (9600407682722,9600407682728) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (2293417/33554432:ℚ) (142264229770,142264229777) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (8192343/33554432:ℚ) (1070190929667,1070190929686) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (28507817/33554432:ℚ) (7723372054886,7723372054902) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw286,pw226,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower qLo qHi (16626157/16777216:ℚ) (9857669141958,9857669141962) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (897517/16777216:ℚ) (96480446584,96480446590) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (3821075/16777216:ℚ) (958533234499,958533234517) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (14004717/16777216:ℚ) (7510463349566,7510463349584) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw286,pw99,![pw291,pw292,pw293,pw294]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw56.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw102.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110110 : Fin 3 → ℚ := ![(36291/131072:ℚ), (-147467/524288:ℚ), (-932601/1048576:ℚ)]

private def mixed_100101110110 : ℚ := (8683/8192:ℚ)

private def form_100101110110 : CornerBilinear := cornerBilinearOf 2 shift_100101110110 mixed_100101110110

private theorem check_100101110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110110) (cross:=mixed_100101110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110110) (ps:=profiles) box_100101110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt59 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw243,pw43,pw86] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_100101110111 : RayRectangle := box_10010111011.half false true

private theorem check_100101110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110111 :=
  adaptiveCornerCheck_omitted (r:=box_100101110111) (main:=2) ![⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111011 :=
  adaptiveCornerCheck_split box_10010111011 false check_100101110110 check_100101110111

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_split box_1001011101 true check_10010111010 check_10010111011

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private def box_1001011110 : RayRectangle := box_100101111.half false false

private def box_10010111100 : RayRectangle := box_1001011110.half true false

private def box_100101111000 : RayRectangle := box_10010111100.half false false

private def pw295 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (8110721/8388608:ℚ) (9480064771179,9480064771185) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (246401/8388608:ℚ) (37304589675,37304589680) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (1588607/8388608:ℚ) (715467178670,715467178685) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (7324289/8388608:ℚ) (8065048644971,8065048644985) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw295,pw99,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (8268205/8388608:ℚ) (9773464782999,9773464783003) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (141741/8388608:ℚ) (15528815124,15528815127) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1431123/8388608:ℚ) (606356855235,606356855250) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (7219629/8388608:ℚ) (7883154496509,7883154496524) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw295,pw115,![pw300,pw301,pw302,pw303]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw100.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111000 : Fin 3 → ℚ := ![(64313/131072:ℚ), (-180889/262144:ℚ), (-1948795/2097152:ℚ)]

private def mixed_100101111000 : ℚ := (25613/8192:ℚ)

private def form_100101111000 : CornerBilinear := cornerBilinearOf 2 shift_100101111000 mixed_100101111000

private theorem check_100101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111000) (cross:=mixed_100101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111000) (ps:=profiles) box_100101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw46,pw81] (by decide +kernel) (gx:=gap32Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100101111001 : RayRectangle := box_10010111100.half false true

private def pw304 := cornerPower qLo qHi (33435355/33554432:ℚ) (9943811718044,9943811718047) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (929499/33554432:ℚ) (33995338981,33995338985) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (6410533/33554432:ℚ) (725505301928,725505301943) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (28192475/33554432:ℚ) (7588402976421,7588402976438) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw269,pw115,![pw304,pw305,pw306,pw307]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw126.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111001 : Fin 3 → ℚ := ![(24349/65536:ℚ), (-270843/524288:ℚ), (-3819515/4194304:ℚ)]

private def mixed_100101111001 : ℚ := (33039/16384:ℚ)

private def form_100101111001 : CornerBilinear := cornerBilinearOf 2 shift_100101111001 mixed_100101111001

private theorem check_100101111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111001) (cross:=mixed_100101111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111001) (ps:=profiles) box_100101111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt59 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw46,pw86] (by decide +kernel) (gx:=gap33Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_split box_10010111100 false check_100101111000 check_100101111001

private def box_10010111101 : RayRectangle := box_1001011110.half true true

private def box_100101111010 : RayRectangle := box_10010111101.half true false

private def box_1001011110100 : RayRectangle := box_100101111010.half false false

private def pw308 := cornerPower qLo qHi (8352275/8388608:ℚ) (9931438627207,9931438627210) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (94739/8388608:ℚ) (8200166437,8200166441) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1347053/8388608:ℚ) (550878746562,550878746576) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (7172627/8388608:ℚ) (7801966468652,7801966468668) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw295,pw144,![pw308,pw309,pw310,pw311]⟩

private def shift_1001011110100 : Fin 3 → ℚ := ![(145101/262144:ℚ), (-8893/8192:ℚ), (-7898867/8388608:ℚ)]

private def mixed_1001011110100 : ℚ := (5261/1024:ℚ)

private def form_1001011110100 : CornerBilinear := cornerBilinearOf 2 shift_1001011110100 mixed_1001011110100

private theorem check_1001011110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011110100) (cross:=mixed_1001011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011110100) (ps:=profiles) box_1001011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt52 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw56,pw81] (by decide +kernel) (gx:=gap32Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1001011110101 : RayRectangle := box_100101111010.half false true

private theorem check_1001011110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001011110101) (main:=2) ![(53791/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111010 :=
  adaptiveCornerCheck_split box_100101111010 false check_1001011110100 check_1001011110101

private def box_100101111011 : RayRectangle := box_10010111101.half true true

private theorem check_100101111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111011 :=
  adaptiveCornerCheck_omitted (r:=box_100101111011) (main:=2) ![⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7751679607929,7751679607945),
    (8856253776909,8856253776931),
    (9344872755736,9344872755750)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_split box_10010111101 true check_100101111010 check_100101111011

private theorem check_1001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 true check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half false true

private theorem check_1001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_omitted (r:=box_1001011111) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 false check_1001011110 check_1001011111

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

private def pw312 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (29080291/33554432:ℚ) (7970632178622,7970632178637) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (12303075/33554432:ℚ) (2038799089283,2038799089308) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (17057053/33554432:ℚ) (3421883968342,3421883968370) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (33274595/33554432:ℚ) (9868140213612,9868140213616) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw312,pw7,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower qLo qHi (32598841/33554432:ℚ) (9552395942257,9552395942263) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (7433017/33554432:ℚ) (917292184177,917292184195) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (13538503/33554432:ℚ) (2372688232858,2372688232884) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (28404537/33554432:ℚ) (7679070644521,7679070644538) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw312,pw15,![pw317,pw318,pw319,pw320]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100 : Fin 3 → ℚ := ![(640441/2097152:ℚ), (-792215/4194304:ℚ), (-7485021/8388608:ℚ)]

private def mixed_1001100 : ℚ := (489323/524288:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt36 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw135,pw32,pw190] (by decide +kernel) (gx:=gap34Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw321 := cornerPower qLo qHi (30804461/33554432:ℚ) (8732536163207,8732536163217) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (9832941/33554432:ℚ) (1429254779531,1429254779553) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (15332883/33554432:ℚ) (2890100424294,2890100424321) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw312,pw312,![pw321,pw322,pw323,pw321]⟩

private def pw324 := cornerPower qLo qHi (32812865/33554432:ℚ) (9651987843885,9651987843890) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (11841345/33554432:ℚ) (1918863245592,1918863245617) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (17518783/33554432:ℚ) (3569856344661,3569856344689) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (28618561/33554432:ℚ) (7770979523717,7770979523733) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw7,pw312,![pw324,pw325,pw326,pw327]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw135.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw135.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(39083/524288:ℚ), (152699/1048576:ℚ), (-13377295/16777216:ℚ)]

private def mixed_10011010 : ℚ := (11/128:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt35 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw45,pw17,pw118] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw328 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (15845867/16777216:ℚ) (9134541752879,9134541752888) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (4311531/16777216:ℚ) (1160732222907,1160732222926) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (7222805/16777216:ℚ) (2629550561184,2629550561210) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (14797291/16777216:ℚ) (8195204971406,8195204971420) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw312,pw328,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (31807165/33554432:ℚ) (9187330869014,9187330869022) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (10835645/33554432:ℚ) (1667053883279,1667053883302) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (16427331/33554432:ℚ) (3223827243868,3223827243895) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (29710013/33554432:ℚ) (8245925521165,8245925521179) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw333,pw312,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (16343107/16777216:ℚ) (9593007213921,9593007213927) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (4808771/16777216:ℚ) (1379950020486,1379950020507) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (7774141/16777216:ℚ) (2954714797307,2954714797335) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (14245955/16777216:ℚ) (7716542704765,7716542704781) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw333,pw328,![pw338,pw339,pw340,pw341]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw135.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw145.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(5951/65536:ℚ), (111959/1048576:ℚ), (-13630723/16777216:ℚ)]

private def mixed_1001101100 : ℚ := (257/2048:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw57,pw16,pw116] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private def box_10011011010 : RayRectangle := box_1001101101.half false false

private def pw342 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (32188415/33554432:ℚ) (9362481056341,9362481056348) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (9119743/33554432:ℚ) (1268469585263,1268469585284) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (14997505/33554432:ℚ) (2790549148193,2790549148220) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (29042687/33554432:ℚ) (7954302308129,7954302308144) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw342,pw328,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (33090181/33554432:ℚ) (9781597538617,9781597538621) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (7924357/33554432:ℚ) (1015238123372,1015238123391) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (14095739/33554432:ℚ) (2529325881870,2529325881896) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (27847301/33554432:ℚ) (7441674773451,7441674773469) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw342,pw15,![pw347,pw348,pw349,pw350]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw135.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011010 : Fin 3 → ℚ := ![(6789/65536:ℚ), (77377/1048576:ℚ), (-13810341/16777216:ℚ)]

private def mixed_10011011010 : ℚ := (5341/32768:ℚ)

private def form_10011011010 : CornerBilinear := cornerBilinearOf 2 shift_10011011010 mixed_10011011010

private theorem check_10011011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011010) (cross:=mixed_10011011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011010) (ps:=profiles) box_10011011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt69 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw19,pw101,pw81] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_10011011011 : RayRectangle := box_1001101101.half false true

private def box_100110110110 : RayRectangle := box_10011011011.half true false

private def pw351 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (32636795/33554432:ℚ) (9570029280620,9570029280626) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (8519547/33554432:ℚ) (1138725127033,1138725127053) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (14549125/33554432:ℚ) (2659478464660,2659478464687) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (28442491/33554432:ℚ) (7695339880413,7695339880429) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw342,pw351,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower qLo qHi (8283067/8388608:ℚ) (9801323542270,9801323542274) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (2253755/8388608:ℚ) (1245460724461,1245460724481) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (3775557/8388608:ℚ) (2821496032567,2821496032594) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (6972347/8388608:ℚ) (7459508677755,7459508677773) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw333,pw351,![pw356,pw357,pw358,pw359]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (13/32:ℚ) (7/16:ℚ) pw71.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((13/32:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw19.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110110 : Fin 3 → ℚ := ![(49749/524288:ℚ), (22835/262144:ℚ), (-1715749/2097152:ℚ)]

private def mixed_100110110110 : ℚ := (1163/8192:ℚ)

private def form_100110110110 : CornerBilinear := cornerBilinearOf 2 shift_100110110110 mixed_100110110110

private theorem check_100110110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110110) (cross:=mixed_100110110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110110) (ps:=profiles) box_100110110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw145,pw101,pw86] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_100110110111 : RayRectangle := box_10011011011.half true true

private theorem check_100110110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110111 :=
  adaptiveCornerCheck_omitted (r:=box_100110110111) (main:=2) ![⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011011 :=
  adaptiveCornerCheck_split box_10011011011 true check_100110110110 check_100110110111

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_split box_1001101101 false check_10011011010 check_10011011011

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def box_10011011100 : RayRectangle := box_1001101110.half false false

private def pw360 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (32309673/33554432:ℚ) (9418443768325,9418443768331) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (11338153/33554432:ℚ) (1791239502091,1791239502115) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (16973399/33554432:ℚ) (3395323046404,3395323046432) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (29163945/33554432:ℚ) (8007003981300,8007003981315) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw360,pw312,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (16592515/16777216:ℚ) (9826073587057,9826073587061) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (5058179/16777216:ℚ) (1495096722959,1495096722981) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (8049021/16777216:ℚ) (3122005596144,3122005596171) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (13971075/16777216:ℚ) (7481888243596,7481888243614) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw360,pw328,![pw365,pw366,pw367,pw368]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw45.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011100 : Fin 3 → ℚ := ![(10983/131072:ℚ), (117839/1048576:ℚ), (-13579259/16777216:ℚ)]

private def mixed_10011011100 : ℚ := (923/8192:ℚ)

private def form_10011011100 : CornerBilinear := cornerBilinearOf 2 shift_10011011100 mixed_10011011100

private theorem check_10011011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011100) (cross:=mixed_10011011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011100) (ps:=profiles) box_10011011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw57,pw32,pw81] (by decide +kernel) (gx:=gap43Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_10011011101 : RayRectangle := box_1001101110.half false true

private def box_100110111010 : RayRectangle := box_10011011101.half true false

private def pw369 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (16372679/16777216:ℚ) (9620533622966,9620533622971) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (5362631/16777216:ℚ) (1640217851331,1640217851354) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (8268857/16777216:ℚ) (3258228780169,3258228780197) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (14275527/16777216:ℚ) (7741946254458,7741946254475) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw360,pw369,![pw370,pw371,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (519483/524288:ℚ) (9855131062000,9855131062004) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (175419/524288:ℚ) (1763441151575,1763441151599) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (266949/524288:ℚ) (3430690390146,3430690390174) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (437563/524288:ℚ) (7508167668935,7508167668952) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw7,pw369,![pw374,pw375,pw376,pw377]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (15/32:ℚ) (1/2:ℚ) pw101.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((15/32:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw57.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110111010 : Fin 3 → ℚ := ![(2547/32768:ℚ), (64033/524288:ℚ), (-13507637/16777216:ℚ)]

private def mixed_100110111010 : ℚ := (819/8192:ℚ)

private def form_100110111010 : CornerBilinear := cornerBilinearOf 2 shift_100110111010 mixed_100110111010

private theorem check_100110111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110111010) (cross:=mixed_100110111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110111010) (ps:=profiles) box_100110111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt71 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw135,pw32,pw86] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_100110111011 : RayRectangle := box_10011011101.half true true

private theorem check_100110111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111011 :=
  adaptiveCornerCheck_omitted (r:=box_100110111011) (main:=2) ![⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011101 :=
  adaptiveCornerCheck_split box_10011011101 true check_100110111010 check_100110111011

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

private def box_100111000 : RayRectangle := box_10011100.half false false

private def box_1001110000 : RayRectangle := box_100111000.half true false

private def pw378 := cornerPower qLo qHi (3952247/4194304:ℚ) (9100869431116,9100869431124) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (544375/4194304:ℚ) (393111643500,393111643512) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (1290633/4194304:ℚ) (1544278512171,1544278512193) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (3690103/4194304:ℚ) (8162856115026,8162856115040) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw269,![pw378,pw379,pw380,pw381]⟩

private def pw382 := cornerPower qLo qHi (31621487/33554432:ℚ) (9102471247546,9102471247554) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (6455663/33554432:ℚ) (733617213876,733617213892) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (12418705/33554432:ℚ) (2069252849004,2069252849029) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (29524335/33554432:ℚ) (8164394902327,8164394902341) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw328,pw15,![pw382,pw383,pw384,pw385]⟩

private def pw386 := cornerPower qLo qHi (8141815/8388608:ℚ) (9537732635029,9537732635035) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (1326071/8388608:ℚ) (537340892072,537340892086) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (2868233/8388608:ℚ) (1825104997421,1825104997445) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (7093239/8388608:ℚ) (7665542926409,7665542926426) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw328,pw269,![pw386,pw387,pw388,pw389]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw56.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(19685/131072:ℚ), (5823/1048576:ℚ), (-14171883/16777216:ℚ)]

private def mixed_1001110000 : ℚ := (4849/16384:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw46,pw135,pw116] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half true true

private def box_10011100010 : RayRectangle := box_1001110001.half false false

private def pw390 := cornerPower qLo qHi (32090843/33554432:ℚ) (9317539285163,9317539285171) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (4827867/33554432:ℚ) (462881839817,462881839829) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (10900773/33554432:ℚ) (1682962916027,1682962916050) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (28945115/33554432:ℚ) (7911988477730,7911988477745) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw351,pw269,![pw390,pw391,pw392,pw393]⟩

private def pw394 := cornerPower qLo qHi (4135161/4194304:ℚ) (9777431303349,9777431303353) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (465145/4194304:ℚ) (306370828803,306370828813) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (1238791/4194304:ℚ) (1447124208902,1447124208924) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (3479801/4194304:ℚ) (7437908478810,7437908478827) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw351,pw42,![pw394,pw395,pw396,pw397]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw43.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw100.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100010 : Fin 3 → ℚ := ![(2933/16384:ℚ), (-34587/524288:ℚ), (-7205537/8388608:ℚ)]

private def mixed_10011100010 : ℚ := (14145/32768:ℚ)

private def form_10011100010 : CornerBilinear := cornerBilinearOf 2 shift_10011100010 mixed_10011100010

private theorem check_10011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100010) (cross:=mixed_10011100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100010) (ps:=profiles) box_10011100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt57 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw126,pw57,pw81] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_10011100011 : RayRectangle := box_1001110001.half false true

private def box_100111000110 : RayRectangle := box_10011100011.half true false

private def pw398 := cornerPower qLo qHi (16290539/16777216:ℚ) (9544147418340,9544147418346) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (2134763/16777216:ℚ) (380953319996,380953320007) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (5205269/16777216:ℚ) (1564589683151,1564589683174) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (14193387/16777216:ℚ) (7671460782074,7671460782090) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw351,pw295,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (33051807/33554432:ℚ) (9763624589062,9763624589067) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (4740255/33554432:ℚ) (449639024223,449639024235) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (10988385/33554432:ℚ) (1704452025679,1704452025703) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (27808927/33554432:ℚ) (7425427947376,7425427947394) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw328,pw295,![pw402,pw403,pw404,pw405]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (5/16:ℚ) pw19.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw126.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000110 : Fin 3 → ℚ := ![(81999/524288:ℚ), (-17139/524288:ℚ), (-3568609/4194304:ℚ)]

private def mixed_100111000110 : ℚ := (711/2048:ℚ)

private def form_100111000110 : CornerBilinear := cornerBilinearOf 2 shift_100111000110 mixed_100111000110

private theorem check_100111000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000110) (cross:=mixed_100111000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000110) (ps:=profiles) box_100111000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw56,pw57,pw86] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_100111000111 : RayRectangle := box_10011100011.half true true

private theorem check_100111000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000111 :=
  adaptiveCornerCheck_omitted (r:=box_100111000111) (main:=2) ![⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100011 :=
  adaptiveCornerCheck_split box_10011100011 true check_100111000110 check_100111000111

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_split box_1001110001 false check_10011100010 check_10011100011

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 true check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half false true

private def box_1001110010 : RayRectangle := box_100111001.half true false

private def box_10011100100 : RayRectangle := box_1001110010.half false false

private def pw406 := cornerPower qLo qHi (32109207/33554432:ℚ) (9325991666054,9325991666061) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (6943383/33554432:ℚ) (823383777280,823383777297) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (12979561/33554432:ℚ) (2219315242538,2219315242563) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (28963479/33554432:ℚ) (7919945988160,7919945988176) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw369,pw15,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower qLo qHi (16523379/16777216:ℚ) (9761260734125,9761260734129) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (2891891/16777216:ℚ) (616340831245,616340831259) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (6021005/16777216:ℚ) (1970656816026,1970656816051) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (13901939/16777216:ℚ) (7423291271951,7423291271969) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw369,pw269,![pw410,pw411,pw412,pw413]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw145.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100100 : Fin 3 → ℚ := ![(4341/32768:ℚ), (20583/1048576:ℚ), (-14079043/16777216:ℚ)]

private def mixed_10011100100 : ℚ := (4111/16384:ℚ)

private def form_10011100100 : CornerBilinear := cornerBilinearOf 2 shift_10011100100 mixed_10011100100

private theorem check_10011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100100) (cross:=mixed_10011100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100100) (ps:=profiles) box_10011100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt85 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw46,pw71,pw81] (by decide +kernel) (gx:=gap52Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_10011100101 : RayRectangle := box_1001110010.half false true

private def box_100111001010 : RayRectangle := box_10011100101.half true false

private def pw414 := cornerPower qLo qHi (32574633/33554432:ℚ) (9541155233116,9541155233122) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (6360233/33554432:ℚ) (716503395109,716503395125) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (12514135/33554432:ℚ) (2094511789572,2094511789597) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (28380329/33554432:ℚ) (7668700362484,7668700362501) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw369,pw286,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (2066299/2097152:ℚ) (9767827987692,9767827987696) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (427899/2097152:ℚ) (805227122900,805227122916) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (817285/2097152:ℚ) (2245659896449,2245659896474) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1738619/2097152:ℚ) (7429227465089,7429227465106) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw312,pw286,![pw418,pw419,pw420,pw421]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (3/8:ℚ) pw57.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw46.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111001010 : Fin 3 → ℚ := ![(31259/262144:ℚ), (20549/524288:ℚ), (-13975929/16777216:ℚ)]

private def mixed_100111001010 : ℚ := (3483/16384:ℚ)

private def form_100111001010 : CornerBilinear := cornerBilinearOf 2 shift_100111001010 mixed_100111001010

private theorem check_100111001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111001010) (cross:=mixed_100111001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111001010) (ps:=profiles) box_100111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt92 pt69 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw43,pw71,pw86] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_100111001011 : RayRectangle := box_10011100101.half true true

private theorem check_100111001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001011 :=
  adaptiveCornerCheck_omitted (r:=box_100111001011) (main:=2) ![⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100101 :=
  adaptiveCornerCheck_split box_10011100101 true check_100111001010 check_100111001011

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_split box_1001110010 false check_10011100100 check_10011100101

private def box_1001110011 : RayRectangle := box_100111001.half true true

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
  adaptiveCornerCheck_split box_100111001 true check_1001110010 check_1001110011

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 false check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private def box_100111010 : RayRectangle := box_10011101.half true false

private theorem check_100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111010 :=
  adaptiveCornerCheck_omitted (r:=box_100111010) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100111011 : RayRectangle := box_10011101.half true true

private theorem check_100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111011) (main:=2) ![(109149/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_split box_10011101 true check_100111010 check_100111011

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private theorem check_100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111100 :=
  adaptiveCornerCheck_omitted (r:=box_100111100) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private theorem check_100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111101) (main:=2) ![(109149/524288:ℚ), (97/8192:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private theorem check_10011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011111) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 true check_10011110 check_10011111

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

private def pw422 := cornerPower qLo qHi (27846773/33554432:ℚ) (7441451139322,7441451139340) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (19458165/33554432:ℚ) (4216205578630,4216205578657) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (22484875/33554432:ℚ) (5301995420934,5301995420959) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (36235381/33554432:ℚ) (11295636520145,11295636520158) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw7,pw151,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw151,pw0,![pw426,pw426,pw427,pw428]⟩

private def pw429 := cornerPower qLo qHi (7989727/8388608:ℚ) (9256896899466,9256896899474) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (5892575/8388608:ℚ) (5713350572850,5713350572875) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (6690337/8388608:ℚ) (6986992272467,6986992272486) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw429,pw430,pw431,pw429]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw432 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(111413/4194304:ℚ), (1059329/4194304:ℚ), (-3062553/4194304:ℚ)]

private def mixed_101000 : ℚ := (2437/262144:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt94 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw86,pw81,pw432] (by decide +kernel) (gx:=gap17Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw433 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (14951221/16777216:ℚ) (8330735564328,8330735564342) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (10756917/16777216:ℚ) (4943691872331,4943691872357) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (12311755/16777216:ℚ) (6123238121978,6123238122001) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (17048373/16777216:ℚ) (10257373310681,10257373310686) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw433,pw151,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower qLo qHi (33147577/33554432:ℚ) (9808502444830,9808502444834) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (16370361/33554432:ℚ) (3206124971732,3206124971760) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (21378375/33554432:ℚ) (4894447203905,4894447203931) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (28953273/33554432:ℚ) (7915523147593,7915523147608) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw433,pw7,![pw438,pw439,pw440,pw441]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(24857/524288:ℚ), (426297/2097152:ℚ), (-12872011/16777216:ℚ)]

private def mixed_1010010 : ℚ := (19315/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt35 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw150,pw18,pw87] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def box_101001100 : RayRectangle := box_10100110.half false false

private def pw442 := cornerPower qLo qHi (15753159/16777216:ℚ) (9049982222963,9049982222972) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (9461703/16777216:ℚ) (4034034905381,4034034905409) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (11509817/16777216:ℚ) (5503241168172,5503241168197) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw433,pw433,![pw442,pw443,pw444,pw442]⟩

private def pw445 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (30930587/33554432:ℚ) (8789273620864,8789273620874) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (22541979/33554432:ℚ) (5323353232747,5323353232773) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (25692517/33554432:ℚ) (6549894637236,6549894637258) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (33027739/33554432:ℚ) (9752358262312,9752358262317) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw445,pw151,![pw446,pw447,pw448,pw449]⟩

private def pw450 := cornerPower qLo qHi (8132801/8388608:ℚ) (9521001716491,9521001716497) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (4987073/8388608:ℚ) (4385765953471,4385765953498) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (6022975/8388608:ℚ) (5915036574387,5915036574411) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (7608513/8388608:ℚ) (8566694113580,8566694113592) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw445,pw433,![pw450,pw451,pw452,pw453]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw167.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw167.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(39985/1048576:ℚ), (230343/1048576:ℚ), (-3165643/4194304:ℚ)]

private def mixed_101001100 : ℚ := (3259/131072:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw31,pw44,pw103] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw454 := cornerPower qLo qHi (31726697/33554432:ℚ) (9150519242180,9150519242188) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (21240937/33554432:ℚ) (4844669292783,4844669292810) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (24896407/33554432:ℚ) (6231145785675,6231145785698) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw445,pw445,![pw454,pw455,pw456,pw454]⟩

private def pw457 := cornerPower qLo qHi (16376853/16777216:ℚ) (9624421237806,9624421237812) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (11133973/16777216:ℚ) (5221149779868,5221149779894) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (12983275/16777216:ℚ) (6660965522757,6660965522778) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (15328277/16777216:ℚ) (8666173506305,8666173506316) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw151,pw445,![pw457,pw458,pw459,pw460]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw31.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011010 : Fin 3 → ℚ := ![(35999/1048576:ℚ), (119017/524288:ℚ), (-1571043/2097152:ℚ)]

private def mixed_1010011010 : ℚ := (41/2048:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt102 pt96 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw69,pw55,pw118] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def pw461 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (4030021/4194304:ℚ) (9386350924344,9386350924351) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (2719301/4194304:ℚ) (5031597599511,5031597599537) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (3178939/4194304:ℚ) (6444746560584,6444746560606) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (3898949/4194304:ℚ) (8907116121138,8907116121148) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw461,pw445,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (16521907/16777216:ℚ) (9759882501474,9759882501479) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (10230451/16777216:ℚ) (4565730221020,4565730221047) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (12313933/16777216:ℚ) (6124955083336,6124955083359) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (14949043/16777216:ℚ) (8328812184529,8328812184542) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw461,pw433,![pw466,pw467,pw468,pw469]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw31.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw167.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110110 : Fin 3 → ℚ := ![(317/8192:ℚ), (225127/1048576:ℚ), (-6355529/8388608:ℚ)]

private def mixed_10100110110 : ℚ := (861/32768:ℚ)

private def form_10100110110 : CornerBilinear := cornerBilinearOf 2 shift_10100110110 mixed_10100110110

private theorem check_10100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110110) (cross:=mixed_10100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110110) (ps:=profiles) box_10100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt101 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw150,pw44,pw61] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_10100110111 : RayRectangle := box_1010011011.half false true

private def box_101001101110 : RayRectangle := box_10100110111.half true false

private def pw470 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (32640939/33554432:ℚ) (9571955299896,9571955299901) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (21106603/33554432:ℚ) (4796197328090,4796197328117) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (25030741/33554432:ℚ) (6284518649409,6284518649432) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (30543787/33554432:ℚ) (8615703038342,8615703038353) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw461,pw470,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (33154089/33554432:ℚ) (9811556727675,9811556727679) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (21619753/33554432:ℚ) (4982324205879,4982324205906) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (25566167/33554432:ℚ) (6498915045555,6498915045576) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (30008361/33554432:ℚ) (8377554230609,8377554230622) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw151,pw470,![pw475,pw476,pw477,pw478]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (23/32:ℚ) (3/4:ℚ) pw69.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((23/32:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw150.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101110 : Fin 3 → ℚ := ![(9643/262144:ℚ), (114593/524288:ℚ), (-3166217/4194304:ℚ)]

private def mixed_101001101110 : ℚ := (97/4096:ℚ)

private def form_101001101110 : CornerBilinear := cornerBilinearOf 2 shift_101001101110 mixed_101001101110

private theorem check_101001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101110) (cross:=mixed_101001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101110) (ps:=profiles) box_101001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt106 pt103 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw31,pw44,pw116] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_101001101111 : RayRectangle := box_10100110111.half true true

private def box_1010011011110 : RayRectangle := box_101001101111.half false false

private def pw479 := cornerPower qLo qHi (47/64:ℚ) (6130344405266,6130344405289) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (1028047/1048576:ℚ) (9691478062528,9691478062533) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (667599/1048576:ℚ) (4888930227561,4888930227588) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (790577/1048576:ℚ) (6391389060155,6391389060177) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (946127/1048576:ℚ) (8496316230116,8496316230129) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw479,pw470,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (33300159/33554432:ℚ) (9880159201595,9880159201599) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (20717247/33554432:ℚ) (4656724707833,4656724707860) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (24895809/33554432:ℚ) (6230908567281,6230908567304) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (29630143/33554432:ℚ) (8210818215374,8210818215388) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw479,pw433,![pw484,pw485,pw486,pw487]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (23/32:ℚ) (47/64:ℚ) pw69.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((23/32:ℚ):ℝ) ((47/64:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw167.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011011110 : Fin 3 → ℚ := ![(10199/262144:ℚ), (111293/524288:ℚ), (-3183657/4194304:ℚ)]

private def mixed_1010011011110 : ℚ := (55/2048:ℚ)

private def form_1010011011110 : CornerBilinear := cornerBilinearOf 2 shift_1010011011110 mixed_1010011011110

private theorem check_1010011011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011011110) (cross:=mixed_1010011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011011110) (ps:=profiles) box_1010011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt105 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw150,pw44,pw116] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_1010011011111 : RayRectangle := box_101001101111.half false true

private def box_10100110111110 : RayRectangle := box_1010011011111.half true false

private def pw488 := cornerPower qLo qHi (41/64:ℚ) (4937128221282,4937128221309) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (4137321/4194304:ℚ) (9785527320756,9785527320761) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (2629993/4194304:ℚ) (4772211486492,4772211486519) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (3137175/4194304:ℚ) (6311065567852,6311065567874) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (3744105/4194304:ℚ) (8353000578199,8353000578212) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw479,pw488,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (4169381/4194304:ℚ) (9905983659912,9905983659916) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (2662053/4194304:ℚ) (4864743216682,4864743216709) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (3170651/4194304:ℚ) (6418135574504,6418135574526) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (3710629/4194304:ℚ) (8234939041736,8234939041749) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw151,pw488,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def gap68Cap : ℚ := cornerBlendUpper qHi (47/64:ℚ) (3/4:ℚ) pw497.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((47/64:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw497 (B:=(47/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw498 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def gap69Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-41/64:ℚ) pw498.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-41/64:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw498 (B:=(41/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110111110 : Fin 3 → ℚ := ![(9969/262144:ℚ), (56145/262144:ℚ), (-12712751/16777216:ℚ)]

private def mixed_10100110111110 : ℚ := (105/4096:ℚ)

private def form_10100110111110 : CornerBilinear := cornerBilinearOf 2 shift_10100110111110 mixed_10100110111110

private theorem check_10100110111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110111110) (cross:=mixed_10100110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110111110) (ps:=profiles) box_10100110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt110 pt107 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw150,pw44,pw81] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_10100110111111 : RayRectangle := box_1010011011111.half true true

private def box_101001101111110 : RayRectangle := box_10100110111111.half false false

private def pw499 := cornerPower qLo qHi (95/128:ℚ) (6234031151745,6234031151768) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (33226805/33554432:ℚ) (9845686093238,9845686093242) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (21168181/33554432:ℚ) (4818394290743,4818394290770) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (25231307/33554432:ℚ) (6364518672537,6364518672560) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (29818933/33554432:ℚ) (8293890955850,8293890955864) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw499,pw488,![pw500,pw501,pw502,pw503]⟩

private def pw504 := cornerPower qLo qHi (8357085/8388608:ℚ) (9940505229908,9940505229911) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (5211357/8388608:ℚ) (4702473085662,4702473085689) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (6257443/8388608:ℚ) (6284133050174,6284133050196) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (7374045/8388608:ℚ) (8152058252514,8152058252528) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw499,pw433,![pw504,pw505,pw506,pw507]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (47/64:ℚ) (95/128:ℚ) pw497.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((47/64:ℚ):ℝ) ((95/128:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw497 (B:=(47/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := cornerBlendUpper qHi (-41/64:ℚ) (-5/8:ℚ) pw167.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((-41/64:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101111110 : Fin 3 → ℚ := ![(5131/131072:ℚ), (55289/262144:ℚ), (-12748129/16777216:ℚ)]

private def mixed_101001101111110 : ℚ := (7/256:ℚ)

private def form_101001101111110 : CornerBilinear := cornerBilinearOf 2 shift_101001101111110 mixed_101001101111110

private theorem check_101001101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101111110) (cross:=mixed_101001101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101111110) (ps:=profiles) box_101001101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt109 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw150,pw44,pw81] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_101001101111111 : RayRectangle := box_10100110111111.half false true

private theorem check_101001101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101111111 :=
  adaptiveCornerCheck_omitted (r:=box_101001101111111) (main:=2) ![⟨(6286114860485,6286114860508),
    (8399536709720,8399536709750),
    (8451144436577,8451144436606)⟩,⟨(4842040359606,4842040359633),
    (7706736735661,7706736735700),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8264995027534,8264995027548),
    (9248618931175,9248618931191),
    (9392736706477,9392736706490)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100110111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111111 :=
  adaptiveCornerCheck_split box_10100110111111 false check_101001101111110 check_101001101111111

private theorem check_1010011011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011111 :=
  adaptiveCornerCheck_split box_1010011011111 true check_10100110111110 check_10100110111111

private theorem check_101001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101111 :=
  adaptiveCornerCheck_split box_101001101111 false check_1010011011110 check_1010011011111

private theorem check_10100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111 :=
  adaptiveCornerCheck_split box_10100110111 true check_101001101110 check_101001101111

private theorem check_1010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011 :=
  adaptiveCornerCheck_split box_1010011011 false check_10100110110 check_10100110111

private theorem check_101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101 :=
  adaptiveCornerCheck_split box_101001101 true check_1010011010 check_1010011011

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_split box_10100110 false check_101001100 check_101001101

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw508 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (16160993/16777216:ℚ) (9424133317559,9424133317566) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (8820961/16777216:ℚ) (3609708561132,3609708561160) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (11101983/16777216:ℚ) (5197393197658,5197393197684) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (15112417/16777216:ℚ) (8473541168402,8473541168414) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw433,pw508,![pw509,pw510,pw511,pw512]⟩

private def pw513 := cornerPower qLo qHi (33344573/33554432:ℚ) (9901053407368,9901053407372) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (18664509/33554432:ℚ) (3946910122653,3946910122680) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (23278531/33554432:ℚ) (5601662715892,5601662715917) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (29150269/33554432:ℚ) (8001053634419,8001053634434) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw445,pw508,![pw513,pw514,pw515,pw516]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw80.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(5835/131072:ℚ), (104959/524288:ℚ), (-6433411/8388608:ℚ)]

private def mixed_1010011100 : ℚ := (2299/65536:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt114 pt101 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw167,pw69,pw61] (by decide +kernel) (gx:=gap58Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private def box_10100111010 : RayRectangle := box_1010011101.half false false

private def box_101001110100 : RayRectangle := box_10100111010.half true false

private def pw517 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (8183375/8388608:ℚ) (9615012418213,9615012418219) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (4251215/8388608:ℚ) (3405303243409,3405303243437) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (5448113/8388608:ℚ) (5045551185180,5045551185206) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (7396943/8388608:ℚ) (8192216256551,8192216256565) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw433,pw517,![pw518,pw519,pw520,pw521]⟩

private def pw522 := cornerPower qLo qHi (32833195/33554432:ℚ) (9661467829339,9661467829344) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (18153131/33554432:ℚ) (3776892467654,3776892467682) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (22741333/33554432:ℚ) (5398162900021,5398162900046) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (29687467/33554432:ℚ) (8236009700912,8236009700926) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw470,pw508,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (33244023/33554432:ℚ) (9853773790950,9853773790954) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (17515383/33554432:ℚ) (3568758299856,3568758299884) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (22330505/33554432:ℚ) (5244417367178,5244417367204) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (29049719/33554432:ℚ) (7957355076865,7957355076880) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw470,pw517,![pw526,pw527,pw528,pw529]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw167.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap74Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw32.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110100 : Fin 3 → ℚ := ![(25427/524288:ℚ), (49527/262144:ℚ), (-6487401/8388608:ℚ)]

private def mixed_101001110100 : ℚ := (343/8192:ℚ)

private def form_101001110100 : CornerBilinear := cornerBilinearOf 2 shift_101001110100 mixed_101001110100

private theorem check_101001110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110100) (cross:=mixed_101001110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110100) (ps:=profiles) box_101001110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt116 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw80,pw31,pw81] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_101001110101 : RayRectangle := box_10100111010.half true true

private def box_1010011101010 : RayRectangle := box_101001110101.half false false

private def pw530 := cornerPower qLo qHi (515449/524288:ℚ) (9734110998384,9734110998388) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (269689/524288:ℚ) (3486669085256,3486669085284) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (344711/524288:ℚ) (5144639055021,5144639055047) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (458105/524288:ℚ) (8074459375054,8074459375069) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw488,pw517,![pw530,pw531,pw532,pw533]⟩

private def pw534 := cornerPower qLo qHi (33402429/33554432:ℚ) (9928295717140,9928295717143) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (16625213/33554432:ℚ) (3285594018372,3285594018400) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (21647811/33554432:ℚ) (4992576516305,4992576516332) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (28683837/33554432:ℚ) (7799091413125,7799091413141) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw488,pw7,![pw534,pw535,pw536,pw537]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (41/64:ℚ) pw167.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((41/64:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap76Cap : ℚ := cornerBlendUpper qHi (-17/32:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((-17/32:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011101010 : Fin 3 → ℚ := ![(3359/65536:ℚ), (94851/524288:ℚ), (-13047273/16777216:ℚ)]

private def mixed_1010011101010 : ℚ := (3/64:ℚ)

private def form_1010011101010 : CornerBilinear := cornerBilinearOf 2 shift_1010011101010 mixed_1010011101010

private theorem check_1010011101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011101010) (cross:=mixed_1010011101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011101010) (ps:=profiles) box_1010011101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt98 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw32,pw31,pw81] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_1010011101011 : RayRectangle := box_101001110101.half false true

private def box_10100111010110 : RayRectangle := box_1010011101011.half true false

private theorem check_10100111010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111010110 :=
  adaptiveCornerCheck_omitted (r:=box_10100111010110) (main:=2) ![⟨(5032896847427,5032896847453),
    (7706736735661,7706736735700),
    (7816141442623,7816141442661)⟩,⟨(3584357364111,3584357364138),
    (6907329645557,6907329645606),
    (6787754984220,6787754984271)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9151649036351,9151649036368),
    (9344872755736,9344872755750)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10100111010111 : RayRectangle := box_1010011101011.half true true

private theorem check_10100111010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111010111 :=
  adaptiveCornerCheck_omitted (r:=box_10100111010111) (main:=2) ![⟨(5032896847427,5032896847453),
    (7706736735661,7706736735700),
    (7816141442623,7816141442661)⟩,⟨(3416259908262,3416259908290),
    (6787754984220,6787754984271),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9053944576526,9053944576545),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101011 :=
  adaptiveCornerCheck_split box_1010011101011 true check_10100111010110 check_10100111010111

private theorem check_101001110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110101 :=
  adaptiveCornerCheck_split box_101001110101 false check_1010011101010 check_1010011101011

private theorem check_10100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111010 :=
  adaptiveCornerCheck_split box_10100111010 true check_101001110100 check_101001110101

private def box_10100111011 : RayRectangle := box_1010011101.half false true

private def box_101001110110 : RayRectangle := box_10100111011.half true false

private def box_1010011101100 : RayRectangle := box_101001110110.half false false

private def pw538 := cornerPower qLo qHi (43/64:ℚ) (5324253436601,5324253436627) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (1034027/1048576:ℚ) (9780980502823,9780980502827) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (575275/1048576:ℚ) (3861549298748,3861549298776) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (719061/1048576:ℚ) (5499572987072,5499572987097) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (919339/1048576:ℚ) (8118209204389,8118209204403) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw538,pw508,![pw539,pw540,pw541,pw542]⟩

private def pw543 := cornerPower qLo qHi (1046855/1048576:ℚ) (9973998920948,9973998920952) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (555335/1048576:ℚ) (3651566687595,3651566687623) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (706233/1048576:ℚ) (5344882535902,5344882535927) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (899399/1048576:ℚ) (7840904986601,7840904986617) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw538,pw517,![pw543,pw544,pw545,pw546]⟩

private def gap77Cap : ℚ := cornerBlendUpper qHi (21/32:ℚ) (43/64:ℚ) pw150.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((21/32:ℚ):ℝ) ((43/64:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011101100 : Fin 3 → ℚ := ![(12451/262144:ℚ), (24879/131072:ℚ), (-12963777/16777216:ℚ)]

private def mixed_1010011101100 : ℚ := (83/2048:ℚ)

private def form_1010011101100 : CornerBilinear := cornerBilinearOf 2 shift_1010011101100 mixed_1010011101100

private theorem check_1010011101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011101100) (cross:=mixed_1010011101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011101100) (ps:=profiles) box_1010011101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt118 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw80,pw31,pw81] (by decide +kernel) (gx:=gap77Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_1010011101101 : RayRectangle := box_101001110110.half false true

private theorem check_1010011101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011101101) (main:=2) ![⟨(5422711526804,5422711526829),
    (7924470231221,7924470231258),
    (8031758343689,8031758343724)⟩,⟨(3842044763828,3842044763856),
    (7142184228789,7142184228836),
    (6907329645557,6907329645606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7978319795984,7978319795999),
    (9053944576526,9053944576545),
    (9344872755736,9344872755750)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110110 :=
  adaptiveCornerCheck_split box_101001110110 false check_1010011101100 check_1010011101101

private def box_101001110111 : RayRectangle := box_10100111011.half true true

private theorem check_101001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001110111) (main:=2) ![(267227/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (192587/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111011 :=
  adaptiveCornerCheck_split box_10100111011 true check_101001110110 check_101001110111

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_split box_1010011101 false check_10100111010 check_10100111011

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private def box_1010011110 : RayRectangle := box_101001111.half true false

private def box_10100111100 : RayRectangle := box_1010011110.half false false

private def box_101001111000 : RayRectangle := box_10100111100.half true false

private def pw547 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (32936749/33554432:ℚ) (9709808881729,9709808881734) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (19305261/33554432:ℚ) (4163814500269,4163814500297) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (23686355/33554432:ℚ) (5758001776380,5758001776404) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (29791021/33554432:ℚ) (8281589479432,8281589479445) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw445,pw547,![pw548,pw549,pw550,pw551]⟩

private def pw552 := cornerPower qLo qHi (33448851/33554432:ℚ) (9950174137261,9950174137264) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (19817363/33554432:ℚ) (4340229488724,4340229488751) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (24222829/33554432:ℚ) (5966067150855,5966067150878) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (29254547/33554432:ℚ) (8046465592825,8046465592839) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw461,pw547,![pw552,pw553,pw554,pw555]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw17.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001111000 : Fin 3 → ℚ := ![(10919/262144:ℚ), (107567/524288:ℚ), (-3202747/4194304:ℚ)]

private def mixed_101001111000 : ℚ := (127/4096:ℚ)

private def form_101001111000 : CornerBilinear := cornerBilinearOf 2 shift_101001111000 mixed_101001111000

private theorem check_101001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001111000) (cross:=mixed_101001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001111000) (ps:=profiles) box_101001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt123 pt105 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw167,pw18,pw116] (by decide +kernel) (gx:=gap62Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_101001111001 : RayRectangle := box_10100111100.half true true

private def box_1010011110010 : RayRectangle := box_101001111001.half false false

private def box_10100111100100 : RayRectangle := box_1010011110010.half true false

private def pw556 := cornerPower qLo qHi (37/64:ℚ) (4195786660534,4195786660562) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (8285093/8388608:ℚ) (9805123537495,9805123537499) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (4746149/8388608:ℚ) (4054729177162,4054729177190) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (5870683/8388608:ℚ) (5679744499426,5679744499450) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (7367589/8388608:ℚ) (8140749029526,8140749029540) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw445,pw556,![pw557,pw558,pw559,pw560]⟩

private def pw561 := cornerPower qLo qHi (45/64:ℚ) (5722058739749,5722058739773) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (2074549/2097152:ℚ) (9829712840185,9829712840189) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (1222581/2097152:ℚ) (4251678776676,4251678776704) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (1497163/2097152:ℚ) (5861699945151,5861699945175) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (1845173/2097152:ℚ) (8163708110490,8163708110504) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw561,pw547,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (8349067/8388608:ℚ) (9925393409636,9925393409639) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (4810123/8388608:ℚ) (4141695000027,4141695000054) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (5937781/8388608:ℚ) (5782976851955,5782976851980) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (7300491/8388608:ℚ) (8023554399978,8023554399993) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw561,pw556,![pw566,pw567,pw568,pw569]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (45/64:ℚ) pw31.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((45/64:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw570 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-37/64:ℚ) pw570.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-37/64:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw570 (B:=(37/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100111100100 : Fin 3 → ℚ := ![(11391/262144:ℚ), (52405/262144:ℚ), (-12864075/16777216:ℚ)]

private def mixed_10100111100100 : ℚ := (139/4096:ℚ)

private def form_10100111100100 : CornerBilinear := cornerBilinearOf 2 shift_10100111100100 mixed_10100111100100

private theorem check_10100111100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100111100100) (cross:=mixed_10100111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100111100100) (ps:=profiles) box_10100111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw17,pw69,pw81] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_10100111100101 : RayRectangle := box_1010011110010.half true true

private theorem check_10100111100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111100101 :=
  adaptiveCornerCheck_omitted (r:=box_10100111100101) (main:=2) ![⟨(5621617296675,5621617296700),
    (8031758343689,8031758343724),
    (8138039096533,8138039096566)⟩,⟨(4106275434812,4106275434839),
    (7257576926331,7257576926376),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9151649036351,9151649036368),
    (9344872755736,9344872755750)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110010 :=
  adaptiveCornerCheck_split box_1010011110010 true check_10100111100100 check_10100111100101

private def box_1010011110011 : RayRectangle := box_101001111001.half false true

private theorem check_1010011110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110011 :=
  adaptiveCornerCheck_omitted (r:=box_1010011110011) (main:=2) ![⟨(5823155146076,5823155146100),
    (8138039096533,8138039096566),
    (8243344026051,8243344026083)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7978319795984,7978319795999),
    (9053944576526,9053944576545),
    (9344872755736,9344872755750)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111001 :=
  adaptiveCornerCheck_split box_101001111001 false check_1010011110010 check_1010011110011

private theorem check_10100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111100 :=
  adaptiveCornerCheck_split box_10100111100 true check_101001111000 check_101001111001

private def box_10100111101 : RayRectangle := box_1010011110.half false true

private def box_101001111010 : RayRectangle := box_10100111101.half true false

private def box_1010011110100 : RayRectangle := box_101001111010.half false false

private def box_10100111101000 : RayRectangle := box_1010011110100.half true false

private def pw571 := cornerPower qLo qHi (39/64:ℚ) (4560896427484,4560896427511) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (33246059/33554432:ℚ) (9854730309856,9854730309860) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (20138859/33554432:ℚ) (4452357115669,4452357115696) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (24425621/33554432:ℚ) (6045425748993,6045425749016) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (29576043/33554432:ℚ) (8187069676132,8187069676146) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw461,pw571,![pw572,pw573,pw574,pw575]⟩

private def pw576 := cornerPower qLo qHi (33502283/33554432:ℚ) (9975378325634,9975378325637) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (20395083/33554432:ℚ) (4542473592392,4542473592419) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (24693685/33554432:ℚ) (6150919921129,6150919921152) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (29307979/33554432:ℚ) (8069771396504,8069771396519) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw479,pw571,![pw576,pw577,pw578,pw579]⟩

private def pw580 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def gap81Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-39/64:ℚ) pw580.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-39/64:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw580 (B:=(39/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100111101000 : Fin 3 → ℚ := ![(10639/262144:ℚ), (54333/262144:ℚ), (-399599/524288:ℚ)]

private def mixed_10100111101000 : ℚ := (121/4096:ℚ)

private def form_10100111101000 : CornerBilinear := cornerBilinearOf 2 shift_10100111101000 mixed_10100111101000

private theorem check_10100111101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100111101000) (cross:=mixed_10100111101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100111101000) (ps:=profiles) box_10100111101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt128 pt109 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw167,pw18,pw81] (by decide +kernel) (gx:=gap66Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_10100111101001 : RayRectangle := box_1010011110100.half true true

private theorem check_10100111101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111101001 :=
  adaptiveCornerCheck_omitted (r:=box_10100111101001) (main:=2) ![⟨(6027300907003,6027300907026),
    (8243344026051,8243344026083),
    (8347703019937,8347703019968)⟩,⟨(4468567003625,4468567003653),
    (7484547983565,7484547983607),
    (7371682281898,7371682281942)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9151649036351,9151649036368),
    (9344872755736,9344872755750)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110100 :=
  adaptiveCornerCheck_split box_1010011110100 true check_10100111101000 check_10100111101001

private def box_1010011110101 : RayRectangle := box_101001111010.half false true

private theorem check_1010011110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010011110101) (main:=2) ![(639835/1048576:ℚ), (455371/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111010 :=
  adaptiveCornerCheck_split box_101001111010 false check_1010011110100 check_1010011110101

private def box_101001111011 : RayRectangle := box_10100111101.half true true

private theorem check_101001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001111011) (main:=2) ![(618193/1048576:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (459345/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111101 :=
  adaptiveCornerCheck_split box_10100111101 true check_101001111010 check_101001111011

private theorem check_1010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110 :=
  adaptiveCornerCheck_split box_1010011110 false check_10100111100 check_10100111101

private def box_1010011111 : RayRectangle := box_101001111.half true true

private theorem check_1010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010011111) (main:=2) ![(575753/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw581 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (15195973/16777216:ℚ) (8547916489009,8547916489021) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (13098821/16777216:ℚ) (6755166289665,6755166289685) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (14164155/16777216:ℚ) (7646433840343,7646433840360) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (17293125/16777216:ℚ) (10491750121710,10491750121717) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw151,pw581,![pw582,pw583,pw584,pw585]⟩

private def pw586 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw581,pw0,![pw586,pw586,pw587,pw588]⟩

private def pw589 := cornerPower qLo qHi (32451973/33554432:ℚ) (9484274581504,9484274581510) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (28257669/33554432:ℚ) (7616234523227,7616234523244) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (30462587/33554432:ℚ) (8579428247571,8579428247583) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw581,pw581,![pw589,pw590,pw591,pw589]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw18.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw86.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101000 : Fin 3 → ℚ := ![(43523/2097152:ℚ), (552899/2097152:ℚ), (-12064339/16777216:ℚ)]

private def mixed_10101000 : ℚ := (457/131072:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw116,pw61,pw70] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def pw592 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (31421943/33554432:ℚ) (9011598913289,9011598913298) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (27227639/33554432:ℚ) (7180929266761,7180929266780) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (29395465/33554432:ℚ) (8107984451684,8107984451698) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (33519095/33554432:ℚ) (9983313511046,9983313511049) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw592,pw581,![pw593,pw594,pw595,pw596]⟩

private def pw597 := cornerPower qLo qHi (32987385/33554432:ℚ) (9733479169090,9733479169095) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (24598777/33554432:ℚ) (6113492729075,6113492729098) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (27830023/33554432:ℚ) (7434357972979,7434357972997) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (30890233/33554432:ℚ) (8771105725494,8771105725505) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw592,pw151,![pw597,pw598,pw599,pw600]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw18.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap85Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010010 : Fin 3 → ℚ := ![(29219/1048576:ℚ), (255975/1048576:ℚ), (-3087795/4194304:ℚ)]

private def mixed_101010010 : ℚ := (95/8192:ℚ)

private def form_101010010 : CornerBilinear := cornerBilinearOf 2 shift_101010010 mixed_101010010

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010) (cross:=mixed_101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010) (ps:=profiles) box_101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt96 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw55,pw81,pw103] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def pw601 := cornerPower qLo qHi (16100571/16777216:ℚ) (9368349009166,9368349009173) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (12954843/16777216:ℚ) (6637860787782,6637860787803) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (14308133/16777216:ℚ) (7769991836423,7769991836439) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw592,pw592,![pw601,pw602,pw603,pw601]⟩

private def pw604 := cornerPower qLo qHi (8307649/8388608:ℚ) (9847466604277,9847466604281) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (6734785/8388608:ℚ) (7060707257984,7060707258003) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (7420991/8388608:ℚ) (8234469462871,8234469462885) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (7783361/8388608:ℚ) (8880812446648,8880812446658) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw581,pw592,![pw604,pw605,pw606,pw607]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw55.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap87Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110 : Fin 3 → ℚ := ![(13305/524288:ℚ), (261889/1048576:ℚ), (-12267955/16777216:ℚ)]

private def mixed_1010100110 : ℚ := (9/1024:ℚ)

private def form_1010100110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110 mixed_1010100110

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110) (cross:=mixed_1010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110) (ps:=profiles) box_1010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt135 pt132 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw78,pw116,pw118] (by decide +kernel) (gx:=gap86Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def pw608 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (8178965/8388608:ℚ) (9606801220402,9606801220408) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (6606101/8388608:ℚ) (6848075742120,6848075742141) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (7287531/8388608:ℚ) (8000990554522,8000990554537) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (7916821/8388608:ℚ) (9123374647894,9123374647903) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw608,pw592,![pw609,pw610,pw611,pw612]⟩

private def pw613 := cornerPower qLo qHi (33501677/33554432:ℚ) (9975092339952,9975092339955) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (25113069/33554432:ℚ) (6317311733848,6317311733870) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (28364307/33554432:ℚ) (7661839663887,7661839663904) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (30355949/33554432:ℚ) (8531875299808,8531875299820) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw608,pw151,![pw613,pw614,pw615,pw616]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw55.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap89Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001110 : Fin 3 → ℚ := ![(3777/131072:ℚ), (251257/1048576:ℚ), (-12406405/16777216:ℚ)]

private def mixed_10101001110 : ℚ := (213/16384:ℚ)

private def form_10101001110 : CornerBilinear := cornerBilinearOf 2 shift_10101001110 mixed_10101001110

private theorem check_10101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001110) (cross:=mixed_10101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001110) (ps:=profiles) box_10101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt134 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw55,pw86,pw61] (by decide +kernel) (gx:=gap88Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_10101001111 : RayRectangle := box_1010100111.half false true

private def box_101010011110 : RayRectangle := box_10101001111.half true false

private def box_1010100111100 : RayRectangle := box_101010011110.half false false

private def pw617 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (2069243/2097152:ℚ) (9789894949323,9789894949327) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (1610491/2097152:ℚ) (6580362266854,6580362266876) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (1797381/2097152:ℚ) (7831117469082,7831117469098) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (1938171/2097152:ℚ) (8825398868155,8825398868166) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw608,pw617,![pw618,pw619,pw620,pw621]⟩

private def pw622 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (16486613/16777216:ℚ) (9726858265564,9726858265569) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (13340885/16777216:ℚ) (6954090730574,6954090730594) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (14708523/16777216:ℚ) (8117421069462,8117421069477) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (15700181/16777216:ℚ) (9001791101670,9001791101679) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw622,pw592,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (16682579/16777216:ℚ) (9910742977456,9910742977460) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (13012563/16777216:ℚ) (6684796837090,6684796837111) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (14512557/16777216:ℚ) (7946675315492,7946675315508) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (15371859/16777216:ℚ) (8705259490576,8705259490587) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw622,pw617,![pw627,pw628,pw629,pw630]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw78.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap91Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw44.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100111100 : Fin 3 → ℚ := ![(3637/131072:ℚ), (31769/131072:ℚ), (-1546049/2097152:ℚ)]

private def mixed_1010100111100 : ℚ := (3/256:ℚ)

private def form_1010100111100 : CornerBilinear := cornerBilinearOf 2 shift_1010100111100 mixed_1010100111100

private theorem check_1010100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100111100) (cross:=mixed_1010100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100111100) (ps:=profiles) box_1010100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt139 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw55,pw81,pw61] (by decide +kernel) (gx:=gap90Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_1010100111101 : RayRectangle := box_101010011110.half false true

private def box_10101001111010 : RayRectangle := box_1010100111101.half true false

private def pw631 := cornerPower qLo qHi (51/64:ℚ) (6977617654195,6977617654214) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (2073061/2097152:ℚ) (9818540402817,9818540402822) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (1647077/2097152:ℚ) (6818864560335,6818864560356) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (1826331/2097152:ℚ) (8031974836242,8031974836257) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (1941989/2097152:ℚ) (8852969533663,8852969533673) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw622,pw631,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower qLo qHi (16713151/16777216:ℚ) (9939544704020,9939544704023) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (13305279/16777216:ℚ) (6924696735515,6924696735535) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (14744129/16777216:ℚ) (8148588318541,8148588318555) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (15402431/16777216:ℚ) (8732716337072,8732716337083) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw581,pw631,![pw636,pw637,pw638,pw639]⟩

private def pw640 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap92Cap : ℚ := cornerBlendUpper qHi (55/64:ℚ) (7/8:ℚ) pw640.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((55/64:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw640 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw641 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def gap93Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-51/64:ℚ) pw641.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-51/64:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw641 (B:=(51/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001111010 : Fin 3 → ℚ := ![(3531/131072:ℚ), (31987/131072:ℚ), (-3086375/4194304:ℚ)]

private def mixed_10101001111010 : ℚ := (11/1024:ℚ)

private def form_10101001111010 : CornerBilinear := cornerBilinearOf 2 shift_10101001111010 mixed_10101001111010

private theorem check_10101001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001111010) (cross:=mixed_10101001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001111010) (ps:=profiles) box_10101001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt142 pt136 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw55,pw81,pw116] (by decide +kernel) (gx:=gap92Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_10101001111011 : RayRectangle := box_1010100111101.half true true

private def box_101010011110110 : RayRectangle := box_10101001111011.half false false

private def pw642 := cornerPower qLo qHi (111/128:ℚ) (7978319795984,7978319795999) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (16648819/16777216:ℚ) (9878973706242,9878973706246) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (13240947/16777216:ℚ) (6871705041245,6871705041266) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (14677389/16777216:ℚ) (8090204468411,8090204468425) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (15469171/16777216:ℚ) (8792766611823,8792766611834) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw642,pw631,![pw643,pw644,pw645,pw646]⟩

private def pw647 := cornerPower qLo qHi (8373449/8388608:ℚ) (9971373385893,9971373385897) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (6538441/8388608:ℚ) (6737242625149,6737242625170) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (7289655/8388608:ℚ) (8004686911145,8004686911160) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (7652553/8388608:ℚ) (8645419319974,8645419319986) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw642,pw617,![pw647,pw648,pw649,pw650]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (55/64:ℚ) (111/128:ℚ) pw640.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((55/64:ℚ):ℝ) ((111/128:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw640 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap95Cap : ℚ := cornerBlendUpper qHi (-51/64:ℚ) (-25/32:ℚ) pw44.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((-51/64:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011110110 : Fin 3 → ℚ := ![(1817/65536:ℚ), (31661/131072:ℚ), (-6189431/8388608:ℚ)]

private def mixed_101010011110110 : ℚ := (3/256:ℚ)

private def form_101010011110110 : CornerBilinear := cornerBilinearOf 2 shift_101010011110110 mixed_101010011110110

private theorem check_101010011110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011110110) (cross:=mixed_101010011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011110110) (ps:=profiles) box_101010011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt141 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw55,pw86,pw116] (by decide +kernel) (gx:=gap94Cap) (gy:=gap95Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) hp (by decide +kernel) hx hy)

private def box_101010011110111 : RayRectangle := box_10101001111011.half false true

private theorem check_101010011110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010011110111) (main:=2) ![(208699/262144:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (731927/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111011 :=
  adaptiveCornerCheck_split box_10101001111011 false check_101010011110110 check_101010011110111

private theorem check_1010100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111101 :=
  adaptiveCornerCheck_split box_1010100111101 true check_10101001111010 check_10101001111011

private theorem check_101010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011110 :=
  adaptiveCornerCheck_split box_101010011110 false check_1010100111100 check_1010100111101

private def box_101010011111 : RayRectangle := box_10101001111.half true true

private def box_1010100111110 : RayRectangle := box_101010011111.half false false

private def box_10101001111100 : RayRectangle := box_1010100111110.half true false

private def box_101010011111000 : RayRectangle := box_10101001111100.half false false

private def pw651 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (2081535/2097152:ℚ) (9882228889122,9882228889126) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (1590015/2097152:ℚ) (6448252553067,6448252553089) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (1785089/2097152:ℚ) (7746403554666,7746403554683) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (1917695/2097152:ℚ) (8678079324623,8678079324634) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw608,pw651,![pw652,pw653,pw654,pw655]⟩

private def pw656 := cornerPower qLo qHi (109/128:ℚ) (7751679607929,7751679607945) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (16618261/16777216:ℚ) (9850250094342,9850250094346) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (12948245/16777216:ℚ) (6632503282777,6632503282799) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (14445803/16777216:ℚ) (7888818732946,7888818732961) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (15438613/16777216:ℚ) (8765252762188,8765252762199) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw656,pw617,![pw657,pw658,pw659,pw660]⟩

private def pw661 := cornerPower qLo qHi (33433167/33554432:ℚ) (9942780370709,9942780370712) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (25568847/33554432:ℚ) (6499994843107,6499994843129) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (28694961/33554432:ℚ) (7803885832199,7803885832215) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (30549583/33554432:ℚ) (8618294467315,8618294467326) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw656,pw651,![pw661,pw662,pw663,pw664]⟩

private def gap96Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (109/128:ℚ) pw78.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((109/128:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw665 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def gap97Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-49/64:ℚ) pw665.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-49/64:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw665 (B:=(49/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011111000 : Fin 3 → ℚ := ![(947/32768:ℚ), (15639/65536:ℚ), (-194025/262144:ℚ)]

private def mixed_101010011111000 : ℚ := (27/2048:ℚ)

private def form_101010011111000 : CornerBilinear := cornerBilinearOf 2 shift_101010011111000 mixed_101010011111000

private theorem check_101010011111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011111000) (cross:=mixed_101010011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011111000) (ps:=profiles) box_101010011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt146 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw44,pw86,pw116] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_101010011111001 : RayRectangle := box_10101001111100.half false true

private def box_1010100111110010 : RayRectangle := box_101010011111001.half true false

private def pw666 := cornerPower qLo qHi (99/128:ℚ) (6655154858678,6655154858699) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (16667395/16777216:ℚ) (9896449675543,9896449675547) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (12866307/16777216:ℚ) (6566103654459,6566103654481) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (14396669/16777216:ℚ) (7846333407979,7846333407995) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (15356675/16777216:ℚ) (8691634537672,8691634537683) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw656,pw666,![pw667,pw668,pw669,pw670]⟩

private def pw671 := cornerPower qLo qHi (33463413/33554432:ℚ) (9957040785315,9957040785318) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (25861237/33554432:ℚ) (6618198585938,6618198585959) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (28926859/33554432:ℚ) (7904080692673,7904080692688) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (30579829/33554432:ℚ) (8631822315069,8631822315081) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw622,pw666,![pw671,pw672,pw673,pw674]⟩

private def pw675 := cornerPower (2-qHi) (2-qLo) (128/109:ℚ) (10689632076114,10689632076136) (by decide +kernel)

private def gap98Cap : ℚ := cornerBlendUpper qHi (109/128:ℚ) (55/64:ℚ) pw675.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((109/128:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw675 (B:=(109/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw676 := cornerPower (2-qHi) (2-qLo) (128/99:ℚ) (11125197143617,11125197143650) (by decide +kernel)

private def gap99Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-99/128:ℚ) pw676.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-99/128:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw676 (B:=(99/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100111110010 : Fin 3 → ℚ := ![(467/16384:ℚ), (31387/131072:ℚ), (-6203241/8388608:ℚ)]

private def mixed_1010100111110010 : ℚ := (13/1024:ℚ)

private def form_1010100111110010 : CornerBilinear := cornerBilinearOf 2 shift_1010100111110010 mixed_1010100111110010

private theorem check_1010100111110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100111110010) (cross:=mixed_1010100111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100111110010) (ps:=profiles) box_1010100111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt149 pt141 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw44,pw86,pw116] (by decide +kernel) (gx:=gap98Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_1010100111110011 : RayRectangle := box_101010011111001.half true true

private theorem check_1010100111110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100111110011) (main:=2) ![(202715/262144:ℚ), (42747/65536:ℚ), (1:ℚ)] ![(412439/524288:ℚ), (87267/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011111001 :=
  adaptiveCornerCheck_split box_101010011111001 true check_1010100111110010 check_1010100111110011

private theorem check_10101001111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111100 :=
  adaptiveCornerCheck_split box_10101001111100 false check_101010011111000 check_101010011111001

private def box_10101001111101 : RayRectangle := box_1010100111110.half true true

private theorem check_10101001111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101001111101) (main:=2) ![(798991/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(412439/524288:ℚ), (171751/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010100111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111110 :=
  adaptiveCornerCheck_split box_1010100111110 true check_10101001111100 check_10101001111101

private def box_1010100111111 : RayRectangle := box_101010011111.half false true

private theorem check_1010100111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100111111) (main:=2) ![(205699/262144:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011111 :=
  adaptiveCornerCheck_split box_101010011111 false check_1010100111110 check_1010100111111

private theorem check_10101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111 :=
  adaptiveCornerCheck_split box_10101001111 true check_101010011110 check_101010011111

private theorem check_1010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111 :=
  adaptiveCornerCheck_split box_1010100111 false check_10101001110 check_10101001111

private theorem check_101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011 :=
  adaptiveCornerCheck_split box_101010011 true check_1010100110 check_1010100111

private theorem check_10101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001 :=
  adaptiveCornerCheck_split box_10101001 false check_101010010 check_101010011

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def pw677 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw677,pw0,![pw678,pw678,pw679,pw680]⟩

private def pw681 := cornerPower qLo qHi (2092627/2097152:ℚ) (9965823040664,9965823040667) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (1830483/2097152:ℚ) (8060935450792,8060935450806) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (1970605/2097152:ℚ) (9060620547943,9060620547952) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (1961555/2097152:ℚ) (8994757501248,8994757501257) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw677,pw581,![pw681,pw682,pw683,pw684]⟩

private def gap100Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw86.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100 : Fin 3 → ℚ := ![(10697/524288:ℚ), (553543/2097152:ℚ), (-6029597/8388608:ℚ)]

private def mixed_101010100 : ℚ := (411/131072:ℚ)

private def form_101010100 : CornerBilinear := cornerBilinearOf 2 shift_101010100 mixed_101010100

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100) (cross:=mixed_101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100) (ps:=profiles) box_101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt132 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw61,pw118,pw190] (by decide +kernel) (gx:=gap100Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw685 := cornerPower qLo qHi (32710257/33554432:ℚ) (9604193636314,9604193636320) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (30613105/33554432:ℚ) (8646714407603,8646714407614) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (32301455/33554432:ℚ) (9414647128453,9414647128460) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw677,pw677,![pw685,pw686,pw687,pw685]⟩

private def pw688 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw688,pw0,![pw689,pw689,pw690,pw691]⟩

private def pw692 := cornerPower qLo qHi (8306361/8388608:ℚ) (9845046904203,9845046904207) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (7782073/8388608:ℚ) (8878483286461,8878483286471) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (8208711/8388608:ℚ) (9662236917264,9662236917269) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (8044217/8388608:ℚ) (9357158332362,9357158332369) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw688,pw677,![pw692,pw693,pw694,pw695]⟩

private def gap101Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw116.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap102Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw116.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(2459/131072:ℚ), (281437/1048576:ℚ), (-2996129/4194304:ℚ)]

private def mixed_10101010100 : ℚ := (49/32768:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw61,pw103,pw103] (by decide +kernel) (gx:=gap101Cap) (gy:=gap102Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw696 := cornerPower qLo qHi (16420947/16777216:ℚ) (9665525267786,9665525267791) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (15896659/16777216:ℚ) (9180992408725,9180992408733) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (16609197/16777216:ℚ) (9841736140764,9841736140768) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw688,pw688,![pw696,pw697,pw698,pw696]⟩

private def pw699 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw699,pw699,pw700,pw699]⟩

private def pw701 := cornerPower qLo qHi (16678559/16777216:ℚ) (9906958050897,9906958050901) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (16154271/16777216:ℚ) (9417921223276,9417921223283) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (16875873/16777216:ℚ) (10093362549286,10093362549290) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw0,pw688,![pw701,pw702,pw703,pw702]⟩

private def gap103Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw61.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap104Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw61.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(9405/524288:ℚ), (141877/524288:ℚ), (-11947475/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (11/16384:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt156 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw118,pw103,pw118] (by decide +kernel) (gx:=gap103Cap) (gy:=gap104Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def pw704 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (16549753/16777216:ℚ) (9785966862836,9785966862841) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (16025465/16777216:ℚ) (9299178323260,9299178323268) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (16742535/16777216:ℚ) (9967256283073,9967256283076) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (16287609/16777216:ℚ) (9541426813607,9541426813613) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw704,pw688,![pw705,pw706,pw707,pw708]⟩

private def pw709 := cornerPower qLo qHi (16741519/16777216:ℚ) (9966297634565,9966297634568) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (15692943/16777216:ℚ) (8995214473711,8995214473721) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (16550769/16777216:ℚ) (9786919072801,9786919072805) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (15955087/16777216:ℚ) (9234533863373,9234533863381) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw704,pw677,![pw709,pw710,pw711,pw712]⟩

private def gap105Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw61.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap106Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw116.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101010110 : Fin 3 → ℚ := ![(2545/131072:ℚ), (69811/262144:ℚ), (-3004345/4194304:ℚ)]

private def mixed_1010101010110 : ℚ := (9/4096:ℚ)

private def form_1010101010110 : CornerBilinear := cornerBilinearOf 2 shift_1010101010110 mixed_1010101010110

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010110) (cross:=mixed_1010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010110) (ps:=profiles) box_1010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt155 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw61,pw118,pw118] (by decide +kernel) (gx:=gap105Cap) (gy:=gap106Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) hp (by decide +kernel) hx hy)

private def box_1010101010111 : RayRectangle := box_101010101011.half false true

private theorem check_1010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101010111) (main:=2) ![(255621/262144:ℚ), (945701/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (997169/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101011 :=
  adaptiveCornerCheck_split box_101010101011 false check_1010101010110 check_1010101010111

private theorem check_10101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101 :=
  adaptiveCornerCheck_split box_10101010101 true check_101010101010 check_101010101011

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def box_101010101100 : RayRectangle := box_10101010110.half true false

private def box_1010101011000 : RayRectangle := box_101010101100.half false false

private def pw713 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (33095369/33554432:ℚ) (9784028340255,9784028340259) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (29949641/33554432:ℚ) (8351586660373,8351586660386) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (31916343/33554432:ℚ) (9237363587664,9237363587672) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (32046793/33554432:ℚ) (9297275966104,9297275966111) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw677,pw713,![pw714,pw715,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (16483925/16777216:ℚ) (9724344824600,9724344824604) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (15435349/16777216:ℚ) (8762315799369,8762315799380) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (16284075/16777216:ℚ) (9538145755192,9538145755198) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (16221781/16777216:ℚ) (9480378780970,9480378780977) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw718,pw677,![pw719,pw720,pw721,pw722]⟩

private def pw723 := cornerPower qLo qHi (33352931/33554432:ℚ) (9904987181660,9904987181664) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (30207203/33554432:ℚ) (8465708263605,8465708263617) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (32183069/33554432:ℚ) (9360016616572,9360016616580) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (31780067/33554432:ℚ) (9174928279153,9174928279161) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw718,pw713,![pw723,pw724,pw725,pw726]⟩

private def gap107Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw116.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap108Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw81.cert.values.hi

private theorem gap108 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011000 : Fin 3 → ℚ := ![(5481/262144:ℚ), (34329/131072:ℚ), (-12086621/16777216:ℚ)]

private def mixed_1010101011000 : ℚ := (31/8192:ℚ)

private def form_1010101011000 : CornerBilinear := cornerBilinearOf 2 shift_1010101011000 mixed_1010101011000

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011000) (cross:=mixed_1010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011000) (ps:=profiles) box_1010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt161 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw116,pw118,pw118] (by decide +kernel) (gx:=gap107Cap) (gy:=gap108Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) hp (by decide +kernel) hx hy)

private def box_1010101011001 : RayRectangle := box_101010101100.half false true

private def box_10101010110010 : RayRectangle := box_1010101011001.half true false

private def pw727 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (4145025/4194304:ℚ) (9814423251179,9814423251184) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (3817345/4194304:ℚ) (8613455667153,8613455667164) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (4046975/4194304:ℚ) (9449014386476,9449014386482) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (4013953/4194304:ℚ) (9327104346988,9327104346995) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw718,pw727,![pw728,pw729,pw730,pw731]⟩

private def pw732 := cornerPower qLo qHi (8354445/8388608:ℚ) (9935528587603,9935528587607) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (7699085/8388608:ℚ) (8728887600699,8728887600710) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (8160627/8388608:ℚ) (9572684566051,9572684566057) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (7961229/8388608:ℚ) (9204619577687,9204619577695) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw688,pw727,![pw732,pw733,pw734,pw735]⟩

private def pw736 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap109Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw736.cert.values.hi

private theorem gap109 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_separated pw736 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw737 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap110Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw737.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw737 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010110010 : Fin 3 → ℚ := ![(2695/131072:ℚ), (17235/65536:ℚ), (-1508705/2097152:ℚ)]

private def mixed_10101010110010 : ℚ := (7/2048:ℚ)

private def form_10101010110010 : CornerBilinear := cornerBilinearOf 2 shift_10101010110010 mixed_10101010110010

private theorem check_10101010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110010) (cross:=mixed_10101010110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110010) (ps:=profiles) box_10101010110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt164 pt155 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw116,pw118,pw61] (by decide +kernel) (gx:=gap109Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private def box_10101010110011 : RayRectangle := box_1010101011001.half true true

private theorem check_10101010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010110011) (main:=2) ![(971045/1048576:ℚ), (447885/524288:ℚ), (1:ℚ)] ![(997169/1048576:ℚ), (460929/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011001 :=
  adaptiveCornerCheck_split box_1010101011001 true check_10101010110010 check_10101010110011

private theorem check_101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101100 :=
  adaptiveCornerCheck_split box_101010101100 false check_1010101011000 check_1010101011001

private def box_101010101101 : RayRectangle := box_10101010110.half true true

private def box_1010101011010 : RayRectangle := box_101010101101.half false false

private def box_10101010110100 : RayRectangle := box_1010101011010.half true false

private def pw738 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (33288505/33554432:ℚ) (9874679370377,9874679370381) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (29618489/33554432:ℚ) (8205700257237,8205700257251) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (31723207/33554432:ℚ) (9148923909275,9148923909283) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (31715641/33554432:ℚ) (9145465726351,9145465726360) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw677,pw738,![pw739,pw740,pw741,pw742]⟩

private def pw743 := cornerPower qLo qHi (33546047/33554432:ℚ) (9996039587499,9996039587502) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (29876031/33554432:ℚ) (8319076376214,8319076376228) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (31989953/33554432:ℚ) (9271153221841,9271153221848) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (31448895/33554432:ℚ) (9023853191436,9023853191445) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw718,pw738,![pw743,pw744,pw745,pw746]⟩

private def pw747 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap111Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-57/64:ℚ) pw747.cert.values.hi

private theorem gap111 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap111Cap:ℝ) :=
  momentBlendGap_rational_separated pw747 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010110100 : Fin 3 → ℚ := ![(2871/131072:ℚ), (2119/8192:ℚ), (-12135921/16777216:ℚ)]

private def mixed_10101010110100 : ℚ := (5/1024:ℚ)

private def form_10101010110100 : CornerBilinear := cornerBilinearOf 2 shift_10101010110100 mixed_10101010110100

private theorem check_10101010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110100) (cross:=mixed_10101010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110100) (ps:=profiles) box_10101010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt166 pt163 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw81,pw61,pw61] (by decide +kernel) (gx:=gap107Cap) (gy:=gap111Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) hp (by decide +kernel) hx hy)

private def box_10101010110101 : RayRectangle := box_1010101011010.half true true

private theorem check_10101010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010110101) (main:=2) ![(945701/1048576:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(60739/65536:ℚ), (109109/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011010 :=
  adaptiveCornerCheck_split box_1010101011010 true check_10101010110100 check_10101010110101

private def box_1010101011011 : RayRectangle := box_101010101101.half false true

private theorem check_1010101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101011011) (main:=2) ![(971045/1048576:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(997169/1048576:ℚ), (448621/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101101 :=
  adaptiveCornerCheck_split box_101010101101 false check_1010101011010 check_1010101011011

private theorem check_10101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110 :=
  adaptiveCornerCheck_split box_10101010110 true check_101010101100 check_101010101101

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private theorem check_10101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010111) (main:=2) ![(31145/32768:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(1:ℚ), (29585/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def box_10101011000 : RayRectangle := box_1010101100.half false false

private def box_101010110000 : RayRectangle := box_10101011000.half true false

private def pw748 := cornerPower qLo qHi (32840453/33554432:ℚ) (9664853104690,9664853104695) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (27597573/33554432:ℚ) (7336179797539,7336179797557) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (30074107/33554432:ℚ) (8406664178179,8406664178192) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (31791877/33554432:ℚ) (9180332884139,9180332884148) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw581,pw608,![pw748,pw749,pw750,pw751]⟩

private def pw752 := cornerPower qLo qHi (32966999/33554432:ℚ) (9723946978598,9723946978603) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (28772695/33554432:ℚ) (7837419349867,7837419349883) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (30996137/33554432:ℚ) (8818814644693,8818814644703) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (31918423/33554432:ℚ) (9238317757139,9238317757147) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw713,pw581,![pw752,pw753,pw754,pw755]⟩

private def pw756 := cornerPower qLo qHi (33355357/33554432:ℚ) (9906129110234,9906129110237) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (28112477/33554432:ℚ) (7554302961011,7554302961029) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (30607779/33554432:ℚ) (8644330212524,8644330212536) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (31258205/33554432:ℚ) (8937284270106,8937284270116) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw713,pw608,![pw756,pw757,pw758,pw759]⟩

private def gap112Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw86.cert.values.hi

private theorem gap112 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap112Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap113Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw78.cert.values.hi

private theorem gap113 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap113Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010110000 : Fin 3 → ℚ := ![(6339/262144:ℚ), (16549/65536:ℚ), (-12227117/16777216:ℚ)]

private def mixed_101010110000 : ℚ := (61/8192:ℚ)

private def form_101010110000 : CornerBilinear := cornerBilinearOf 2 shift_101010110000 mixed_101010110000

private theorem check_101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110000) (cross:=mixed_101010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110000) (ps:=profiles) box_101010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt168 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw86,pw116,pw61] (by decide +kernel) (gx:=gap112Cap) (gy:=gap113Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap113) hp (by decide +kernel) hx hy)

private def box_101010110001 : RayRectangle := box_10101011000.half true true

private def box_1010101100010 : RayRectangle := box_101010110001.half false false

private def pw760 := cornerPower qLo qHi (2068619/2097152:ℚ) (9785216178102,9785216178107) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (1740939/2097152:ℚ) (7444946129603,7444946129620) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (1896309/2097152:ℚ) (8525191970210,8525191970222) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (1970315/2097152:ℚ) (9058507269816,9058507269825) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw738,pw608,![pw760,pw761,pw762,pw763]⟩

private def pw764 := cornerPower qLo qHi (33487971/33554432:ℚ) (9968624963759,9968624963763) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (27196515/33554432:ℚ) (7167923384577,7167923384596) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (29950877/33554432:ℚ) (8352132946379,8352132946392) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (30866531/33554432:ℚ) (8760441246051,8760441246062) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw738,pw592,![pw764,pw765,pw766,pw767]⟩

private def gap114Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw86.cert.values.hi

private theorem gap114 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap114Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap115Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap115 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap115Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100010 : Fin 3 → ℚ := ![(6745/262144:ℚ), (129889/524288:ℚ), (-6147377/8388608:ℚ)]

private def mixed_1010101100010 : ℚ := (19/2048:ℚ)

private def form_1010101100010 : CornerBilinear := cornerBilinearOf 2 shift_1010101100010 mixed_1010101100010

private theorem check_1010101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100010) (cross:=mixed_1010101100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100010) (ps:=profiles) box_1010101100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt136 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw78,pw81,pw61] (by decide +kernel) (gx:=gap114Cap) (gy:=gap115Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap114) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) hp (by decide +kernel) hx hy)

private def box_1010101100011 : RayRectangle := box_101010110001.half false true

private def box_10101011000110 : RayRectangle := box_1010101100011.half true false

private def pw768 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (33292729/33554432:ℚ) (9876665409184,9876665409187) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (27525561/33554432:ℚ) (7305862447011,7305862447029) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (30146119/33554432:ℚ) (8438591226558,8438591226571) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (31195577/33554432:ℚ) (8908919816206,8908919816216) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw738,pw768,![pw769,pw770,pw771,pw772]⟩

private def pw773 := cornerPower qLo qHi (33550147/33554432:ℚ) (9997976031707,9997976031710) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (27782979/33554432:ℚ) (7414449483361,7414449483379) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (30412989/33554432:ℚ) (8557298940769,8557298940781) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (30928707/33554432:ℚ) (8788426912319,8788426912329) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw713,pw768,![pw773,pw774,pw775,pw776]⟩

private def gap116Cap : ℚ := cornerBlendUpper qHi (57/64:ℚ) (29/32:ℚ) pw747.cert.values.hi

private theorem gap116 : MomentBlendGap criticalQ ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap116Cap:ℝ) :=
  momentBlendGap_rational_separated pw747 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw777 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def gap117Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-53/64:ℚ) pw777.cert.values.hi

private theorem gap117 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-53/64:ℚ):ℝ) (gap117Cap:ℝ) :=
  momentBlendGap_rational_separated pw777 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101011000110 : Fin 3 → ℚ := ![(6581/262144:ℚ), (16331/65536:ℚ), (-12274147/16777216:ℚ)]

private def mixed_10101011000110 : ℚ := (35/4096:ℚ)

private def form_10101011000110 : CornerBilinear := cornerBilinearOf 2 shift_10101011000110 mixed_10101011000110

private theorem check_10101011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101011000110) (cross:=mixed_10101011000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101011000110) (ps:=profiles) box_10101011000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt173 pt170 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw78,pw116,pw61] (by decide +kernel) (gx:=gap116Cap) (gy:=gap117Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) hp (by decide +kernel) hx hy)

private def box_10101011000111 : RayRectangle := box_1010101100011.half true true

private theorem check_10101011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101011000111) (main:=2) ![(871187/1048576:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (777891/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100011 :=
  adaptiveCornerCheck_split box_1010101100011 true check_10101011000110 check_10101011000111

private theorem check_101010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110001 :=
  adaptiveCornerCheck_split box_101010110001 false check_1010101100010 check_1010101100011

private theorem check_10101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000 :=
  adaptiveCornerCheck_split box_10101011000 true check_101010110000 check_101010110001

private def box_10101011001 : RayRectangle := box_1010101100.half false true

private def box_101010110010 : RayRectangle := box_10101011001.half true false

private def box_1010101100100 : RayRectangle := box_101010110010.half false false

private def box_10101011001000 : RayRectangle := box_1010101100100.half true false

private def pw778 := cornerPower qLo qHi (2072561/2097152:ℚ) (9814787276277,9814787276281) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (1777649/2097152:ℚ) (7695293996286,7695293996303) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (1925135/2097152:ℚ) (8731502324232,8731502324243) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (1974257/2097152:ℚ) (9087248845581,9087248845590) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw713,pw622,![pw778,pw779,pw780,pw781]⟩

private def pw782 := cornerPower qLo qHi (33224515/33554432:ℚ) (9844610611298,9844610611302) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (29030211/33554432:ℚ) (7948887225558,7948887225573) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (31262909/33554432:ℚ) (8939416072552,8939416072561) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (31651651/33554432:ℚ) (9116237194321,9116237194330) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw727,pw581,![pw782,pw783,pw784,pw785]⟩

private def pw786 := cornerPower qLo qHi (1044327/1048576:ℚ) (9935850910439,9935850910442) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (896871/1048576:ℚ) (7806002808188,7806002808204) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (970905/1048576:ℚ) (8851676224013,8851676224023) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (978791/1048576:ℚ) (8965899310419,8965899310428) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw727,pw622,![pw786,pw787,pw788,pw789]⟩

private def gap118Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw81.cert.values.hi

private theorem gap118 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap118Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap119Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-55/64:ℚ) pw640.cert.values.hi

private theorem gap119 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-55/64:ℚ):ℝ) (gap119Cap:ℝ) :=
  momentBlendGap_rational_separated pw640 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101011001000 : Fin 3 → ℚ := ![(1549/65536:ℚ), (66543/262144:ℚ), (-12207511/16777216:ℚ)]

private def mixed_10101011001000 : ℚ := (7/1024:ℚ)

private def form_10101011001000 : CornerBilinear := cornerBilinearOf 2 shift_10101011001000 mixed_10101011001000

private theorem check_10101011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101011001000) (cross:=mixed_10101011001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101011001000) (ps:=profiles) box_10101011001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt175 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw86,pw116,pw61] (by decide +kernel) (gx:=gap118Cap) (gy:=gap119Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) hp (by decide +kernel) hx hy)

private def box_10101011001001 : RayRectangle := box_1010101100100.half true true

private def box_101010110010010 : RayRectangle := box_10101011001001.half false false

private def pw790 := cornerPower qLo qHi (117/128:ℚ) (8672578755516,8672578755527) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (33289719/33554432:ℚ) (9875250153367,9875250153371) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (28571127/33554432:ℚ) (7750575018025,7750575018041) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (30935561/33554432:ℚ) (8791513940683,8791513940694) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (31454711/33554432:ℚ) (9026498360956,9026498360965) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw790,pw622,![pw791,pw792,pw793,pw794]⟩

private def pw795 := cornerPower qLo qHi (33484085/33554432:ℚ) (9966791579620,9966791579624) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (28241205/33554432:ℚ) (7609202435126,7609202435143) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (30741195/33554432:ℚ) (8704127217577,8704127217588) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (31124789/33554432:ℚ) (8876899749065,8876899749076) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw790,pw608,![pw795,pw796,pw797,pw798]⟩

private def gap120Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (117/128:ℚ) pw81.cert.values.hi

private theorem gap120 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((117/128:ℚ):ℝ) (gap120Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap121Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw78.cert.values.hi

private theorem gap121 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap121Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010110010010 : Fin 3 → ℚ := ![(1577/65536:ℚ), (66023/262144:ℚ), (-12236227/16777216:ℚ)]

private def mixed_101010110010010 : ℚ := (15/2048:ℚ)

private def form_101010110010010 : CornerBilinear := cornerBilinearOf 2 shift_101010110010010 mixed_101010110010010

private theorem check_101010110010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110010010) (cross:=mixed_101010110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110010010) (ps:=profiles) box_101010110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt175 pt170 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw86,pw116,pw61] (by decide +kernel) (gx:=gap120Cap) (gy:=gap121Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) hp (by decide +kernel) hx hy)

private def box_101010110010011 : RayRectangle := box_10101011001001.half false true

private theorem check_101010110010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010110010011) (main:=2) ![(908157/1048576:ℚ), (798991/1048576:ℚ), (1:ℚ)] ![(460929/524288:ℚ), (412439/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001001 :=
  adaptiveCornerCheck_split box_10101011001001 false check_101010110010010 check_101010110010011

private theorem check_1010101100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100100 :=
  adaptiveCornerCheck_split box_1010101100100 true check_10101011001000 check_10101011001001

private def box_1010101100101 : RayRectangle := box_101010110010.half false true

private theorem check_1010101100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101100101) (main:=2) ![(28769/32768:ℚ), (798991/1048576:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110010 :=
  adaptiveCornerCheck_split box_101010110010 false check_1010101100100 check_1010101100101

private def box_101010110011 : RayRectangle := box_10101011001.half true true

private theorem check_101010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010110011) (main:=2) ![(447885/524288:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (801257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001 :=
  adaptiveCornerCheck_split box_10101011001 true check_101010110010 check_101010110011

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_split box_1010101100 false check_10101011000 check_10101011001

private def box_1010101101 : RayRectangle := box_101010110.half true true

private def box_10101011010 : RayRectangle := box_1010101101.half false false

private def box_101010110100 : RayRectangle := box_10101011010.half true false

private def box_1010101101000 : RayRectangle := box_101010110100.half false false

private def box_10101011010000 : RayRectangle := box_1010101101000.half true false

private def box_101010110100000 : RayRectangle := box_10101011010000.half false false

private def box_1010101101000000 : RayRectangle := box_101010110100000.half true false

private def pw799 := cornerPower qLo qHi (103/128:ℚ) (7086352276654,7086352276674) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (8332099/8388608:ℚ) (9893441182894,9893441182897) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (6693699/8388608:ℚ) (6992558010885,6992558010905) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (7396541/8388608:ℚ) (8191510609912,8191510609926) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (7742275/8388608:ℚ) (8806625610100,8806625610111) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw581,pw799,![pw800,pw801,pw802,pw803]⟩

private def pw804 := cornerPower qLo qHi (113/128:ℚ) (8207361466354,8207361466368) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (33359283/33554432:ℚ) (9907977198152,9907977198156) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (27067827/33554432:ℚ) (7114240569113,7114240569132) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (29817421/33554432:ℚ) (8293224409179,8293224409193) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (30999987/33554432:ℚ) (8820550838252,8820550838262) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw804,pw592,![pw805,pw806,pw807,pw808]⟩

private def pw809 := cornerPower qLo qHi (2091067/2097152:ℚ) (9954050499323,9954050499326) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (1681467/2097152:ℚ) (7045895930538,7045895930557) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (1857477/2097152:ℚ) (8250157335485,8250157335499) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (1927227/2097152:ℚ) (8746545739568,8746545739579) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw804,pw799,![pw809,pw810,pw811,pw812]⟩

private def gap122Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (113/128:ℚ) pw86.cert.values.hi

private theorem gap122 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((113/128:ℚ):ℝ) (gap122Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw813 := cornerPower (2-qHi) (2-qLo) (128/103:ℚ) (10943802026648,10943802026677) (by decide +kernel)

private def gap123Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-103/128:ℚ) pw813.cert.values.hi

private theorem gap123 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-103/128:ℚ):ℝ) (gap123Cap:ℝ) :=
  momentBlendGap_rational_separated pw813 (B:=(103/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101101000000 : Fin 3 → ℚ := ![(3529/131072:ℚ), (4005/16384:ℚ), (-3084941/4194304:ℚ)]

private def mixed_1010101101000000 : ℚ := (11/1024:ℚ)

private def form_1010101101000000 : CornerBilinear := cornerBilinearOf 2 shift_1010101101000000 mixed_1010101101000000

private theorem check_1010101101000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101101000000) (cross:=mixed_1010101101000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101101000000) (ps:=profiles) box_1010101101000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt180 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw55,pw81,pw116] (by decide +kernel) (gx:=gap122Cap) (gy:=gap123Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) hp (by decide +kernel) hx hy)

private def box_1010101101000001 : RayRectangle := box_101010110100000.half true true

private theorem check_1010101101000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101101000001) (main:=2) ![(423431/524288:ℚ), (364581/524288:ℚ), (1:ℚ)] ![(215195/262144:ℚ), (743321/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110100000 :=
  adaptiveCornerCheck_split box_101010110100000 true check_1010101101000000 check_1010101101000001

private def box_101010110100001 : RayRectangle := box_10101011010000.half false true

private theorem check_101010110100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010110100001) (main:=2) ![(53687/65536:ℚ), (364581/524288:ℚ), (1:ℚ)] ![(109109/131072:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011010000 :=
  adaptiveCornerCheck_split box_10101011010000 false check_101010110100000 check_101010110100001

private def box_10101011010001 : RayRectangle := box_1010101101000.half true true

private theorem check_10101011010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101011010001) (main:=2) ![(423431/524288:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(109109/131072:ℚ), (731927/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101000 :=
  adaptiveCornerCheck_split box_1010101101000 true check_10101011010000 check_10101011010001

private def box_1010101101001 : RayRectangle := box_101010110100.half false true

private theorem check_1010101101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101101001) (main:=2) ![(871187/1048576:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110100 :=
  adaptiveCornerCheck_split box_101010110100 false check_1010101101000 check_1010101101001

private def box_101010110101 : RayRectangle := box_10101011010.half true true

private theorem check_101010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010110101) (main:=2) ![(423431/524288:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011010 :=
  adaptiveCornerCheck_split box_10101011010 true check_101010110100 check_101010110101

private def box_10101011011 : RayRectangle := box_1010101101.half false true

private theorem check_10101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101011011) (main:=2) ![(447885/524288:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_split box_1010101101 false check_10101011010 check_10101011011

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010111) (main:=2) ![(945701/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(1:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_10101100000 : RayRectangle := box_1010110000.half false false

private def pw814 := cornerPower qLo qHi (4059141/4194304:ℚ) (9494075749275,9494075749281) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (3010565/4194304:ℚ) (5912164981811,5912164981835) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (3411963/4194304:ℚ) (7209402108758,7209402108777) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (3928069/4194304:ℚ) (9012784879825,9012784879834) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw617,pw151,![pw814,pw815,pw816,pw817]⟩

private def pw818 := cornerPower qLo qHi (33267309/33554432:ℚ) (9864715668620,9864715668624) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (22781549/33554432:ℚ) (5413301037604,5413301037630) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (26501523/33554432:ℚ) (6879779748125,6879779748145) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (30121581/33554432:ℚ) (8427707107656,8427707107669) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw617,pw445,![pw818,pw819,pw820,pw821]⟩

private def gap124Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw18.cert.values.hi

private theorem gap124 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap124Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101100000 : Fin 3 → ℚ := ![(273/8192:ℚ), (119485/524288:ℚ), (-3138921/4194304:ℚ)]

private def mixed_10101100000 : ℚ := (617/32768:ℚ)

private def form_10101100000 : CornerBilinear := cornerBilinearOf 2 shift_10101100000 mixed_10101100000

private theorem check_10101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101100000) (cross:=mixed_10101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101100000) (ps:=profiles) box_10101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt103 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw69,pw78,pw61] (by decide +kernel) (gx:=gap124Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_10101100001 : RayRectangle := box_1010110000.half false true

private def box_101011000010 : RayRectangle := box_10101100001.half true false

private def pw822 := cornerPower qLo qHi (32869261/33554432:ℚ) (9678294043888,9678294043893) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (23432077/33554432:ℚ) (5660337994924,5660337994949) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (26899571/33554432:ℚ) (7044276715919,7044276715939) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (30772109/33554432:ℚ) (8718004562369,8718004562380) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw617,pw461,![pw822,pw823,pw824,pw825]⟩

private def pw826 := cornerPower qLo qHi (4172905/4194304:ℚ) (9919257245387,9919257245390) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (2993257/4194304:ℚ) (5858383476885,5858383476909) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (3429271/4194304:ℚ) (7267452378305,7267452378324) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (3779689/4194304:ℚ) (8479175261677,8479175261689) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw592,pw461,![pw826,pw827,pw828,pw829]⟩

private def gap125Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) pw44.cert.values.hi

private theorem gap125 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap125Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap126Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw69.cert.values.hi

private theorem gap126 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap126Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000010 : Fin 3 → ℚ := ![(16703/524288:ℚ), (121205/524288:ℚ), (-12513479/16777216:ℚ)]

private def mixed_101011000010 : ℚ := (139/8192:ℚ)

private def form_101011000010 : CornerBilinear := cornerBilinearOf 2 shift_101011000010 mixed_101011000010

private theorem check_101011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000010) (cross:=mixed_101011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000010) (ps:=profiles) box_101011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt185 pt134 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw18,pw78,pw116] (by decide +kernel) (gx:=gap125Cap) (gy:=gap126Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap125) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap126) hp (by decide +kernel) hx hy)

private def box_101011000011 : RayRectangle := box_10101100001.half true true

private def box_1010110000110 : RayRectangle := box_101011000011.half false false

private def pw830 := cornerPower qLo qHi (33126245/33554432:ℚ) (9798499687728,9798499687732) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (23689061/33554432:ℚ) (5759044417516,5759044417540) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (27166875/33554432:ℚ) (7155545717120,7155545717139) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (30504805/33554432:ℚ) (8598281408835,8598281408847) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw631,pw461,![pw830,pw831,pw832,pw833]⟩

private def pw834 := cornerPower qLo qHi (33524133/33554432:ℚ) (9985691876954,9985691876957) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (23038373/33554432:ℚ) (5510343302989,5510343303014) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (26768987/33554432:ℚ) (6990153633053,6990153633073) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (29854117/33554432:ℚ) (8309406973051,8309406973064) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw631,pw445,![pw834,pw835,pw836,pw837]⟩

private def gap127Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (51/64:ℚ) pw44.cert.values.hi

private theorem gap127 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((51/64:ℚ):ℝ) (gap127Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap128Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap128 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap128Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000110 : Fin 3 → ℚ := ![(1105/32768:ℚ), (3695/16384:ℚ), (-12581949/16777216:ℚ)]

private def mixed_1010110000110 : ℚ := (5/256:ℚ)

private def form_1010110000110 : CornerBilinear := cornerBilinearOf 2 shift_1010110000110 mixed_1010110000110

private theorem check_1010110000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000110) (cross:=mixed_1010110000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000110) (ps:=profiles) box_1010110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt184 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw69,pw55,pw116] (by decide +kernel) (gx:=gap127Cap) (gy:=gap128Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap127) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap128) hp (by decide +kernel) hx hy)

private def box_1010110000111 : RayRectangle := box_101011000011.half false true

private def box_10101100001110 : RayRectangle := box_1010110000111.half true false

private def box_101011000011100 : RayRectangle := box_10101100001110.half false false

private def pw838 := cornerPower qLo qHi (33324949/33554432:ℚ) (9891819447106,9891819447110) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (23363477/33554432:ℚ) (5634095658291,5634095658316) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (26968171/33554432:ℚ) (7072771007473,7072771007493) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (30179221/33554432:ℚ) (8453282221213,8453282221225) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw631,pw561,![pw838,pw839,pw840,pw841]⟩

private def pw842 := cornerPower qLo qHi (33254741/33554432:ℚ) (9858809524088,9858809524092) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (23817557/33554432:ℚ) (5808634990748,5808634990772) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (27300523/33554432:ℚ) (7211419561135,7211419561154) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (30371157/33554432:ℚ) (8538651019142,8538651019154) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw799,pw461,![pw842,pw843,pw844,pw845]⟩

private def pw846 := cornerPower qLo qHi (1045419/1048576:ℚ) (9952322782929,9952322782933) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (734123/1048576:ℚ) (5683273287364,5683273287388) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (846933/1048576:ℚ) (7128421442064,7128421442083) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (938923/1048576:ℚ) (8394009395713,8394009395726) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw799,pw561,![pw846,pw847,pw848,pw849]⟩

private def gap129Cap : ℚ := cornerBlendUpper qHi (51/64:ℚ) (103/128:ℚ) pw641.cert.values.hi

private theorem gap129 : MomentBlendGap criticalQ ((51/64:ℚ):ℝ) ((103/128:ℚ):ℝ) (gap129Cap:ℝ) :=
  momentBlendGap_rational_separated pw641 (B:=(51/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw850 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def gap130Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-45/64:ℚ) pw850.cert.values.hi

private theorem gap130 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-45/64:ℚ):ℝ) (gap130Cap:ℝ) :=
  momentBlendGap_rational_separated pw850 (B:=(45/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000011100 : Fin 3 → ℚ := ![(2139/65536:ℚ), (29833/131072:ℚ), (-12556425/16777216:ℚ)]

private def mixed_101011000011100 : ℚ := (37/2048:ℚ)

private def form_101011000011100 : CornerBilinear := cornerBilinearOf 2 shift_101011000011100 mixed_101011000011100

private theorem check_101011000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000011100) (cross:=mixed_101011000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000011100) (ps:=profiles) box_101011000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt187 pt189 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw69,pw78,pw116] (by decide +kernel) (gx:=gap129Cap) (gy:=gap130Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap129) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap130) hp (by decide +kernel) hx hy)

private def box_101011000011101 : RayRectangle := box_10101100001110.half false true

private theorem check_101011000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000011101 :=
  adaptiveCornerCheck_omitted (r:=box_101011000011101) (main:=2) ![⟨(7140951979068,7140951979087),
    (8806340693318,8806340693342),
    (8856253776909,8856253776931)⟩,⟨(5823155146076,5823155146100),
    (8243344026051,8243344026083),
    (8138039096533,8138039096566)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8497013663742,8497013663754),
    (9344872755736,9344872755750),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001110 :=
  adaptiveCornerCheck_split box_10101100001110 false check_101011000011100 check_101011000011101

private def box_10101100001111 : RayRectangle := box_1010110000111.half true true

private theorem check_10101100001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101100001111) (main:=2) ![(364581/524288:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (300173/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000111 :=
  adaptiveCornerCheck_split box_1010110000111 true check_10101100001110 check_10101100001111

private theorem check_101011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000011 :=
  adaptiveCornerCheck_split box_101011000011 false check_1010110000110 check_1010110000111

private theorem check_10101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001 :=
  adaptiveCornerCheck_split box_10101100001 true check_101011000010 check_101011000011

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_split box_1010110000 false check_10101100000 check_10101100001

private def box_1010110001 : RayRectangle := box_101011000.half true true

private def box_10101100010 : RayRectangle := box_1010110001.half false false

private def box_101011000100 : RayRectangle := box_10101100010.half true false

private def box_1010110001000 : RayRectangle := box_101011000100.half false false

private def pw851 := cornerPower qLo qHi (8252625/8388608:ℚ) (9744291568844,9744291568849) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (5631185/8388608:ℚ) (5316902231244,5316902231270) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (6558511/8388608:ℚ) (6770049427665,6770049427686) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (7597265/8388608:ℚ) (8546630003147,8546630003159) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw651,pw445,![pw851,pw852,pw853,pw854]⟩

private def pw855 := cornerPower qLo qHi (16705347/16777216:ℚ) (9932189663208,9932189663211) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (10938179/16777216:ℚ) (5076376183417,5076376183444) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (12916925/16777216:ℚ) (6607093564639,6607093564661) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (14870339/16777216:ℚ) (8259419175915,8259419175928) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw651,pw470,![pw855,pw856,pw857,pw858]⟩

private def gap131Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (49/64:ℚ) pw18.cert.values.hi

private theorem gap131 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((49/64:ℚ):ℝ) (gap131Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110001000 : Fin 3 → ℚ := ![(2377/65536:ℚ), (114833/524288:ℚ), (-3164597/4194304:ℚ)]

private def mixed_1010110001000 : ℚ := (189/8192:ℚ)

private def form_1010110001000 : CornerBilinear := cornerBilinearOf 2 shift_1010110001000 mixed_1010110001000

private theorem check_1010110001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110001000) (cross:=mixed_1010110001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110001000) (ps:=profiles) box_1010110001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt107 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw31,pw55,pw116] (by decide +kernel) (gx:=gap131Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap131) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1010110001001 : RayRectangle := box_101011000100.half false true

private def box_10101100010010 : RayRectangle := box_1010110001001.half true false

private def pw859 := cornerPower qLo qHi (16605173/16777216:ℚ) (9837957207103,9837957207107) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (11100149/16777216:ℚ) (5196032435091,5196032435117) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (13017099/16777216:ℚ) (6688490537598,6688490537619) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (15032309/16777216:ℚ) (8402460491732,8402460491745) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw651,pw538,![pw859,pw860,pw861,pw862]⟩

private def pw863 := cornerPower qLo qHi (16733533/16777216:ℚ) (9958763615936,9958763615939) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (11228509/16777216:ℚ) (5291587960238,5291587960263) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (13150883/16777216:ℚ) (6797770053269,6797770053290) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (14898525/16777216:ℚ) (8284246031248,8284246031262) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw617,pw538,![pw863,pw864,pw865,pw866]⟩

private def gap132Cap : ℚ := cornerBlendUpper qHi (49/64:ℚ) (25/32:ℚ) pw665.cert.values.hi

private theorem gap132 : MomentBlendGap criticalQ ((49/64:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap132Cap:ℝ) :=
  momentBlendGap_rational_separated pw665 (B:=(49/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw867 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def gap133Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-43/64:ℚ) pw867.cert.values.hi

private theorem gap133 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-43/64:ℚ):ℝ) (gap133Cap:ℝ) :=
  momentBlendGap_rational_separated pw867 (B:=(43/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101100010010 : Fin 3 → ℚ := ![(9251/262144:ℚ), (57937/262144:ℚ), (-12634751/16777216:ℚ)]

private def mixed_10101100010010 : ℚ := (89/4096:ℚ)

private def form_10101100010010 : CornerBilinear := cornerBilinearOf 2 shift_10101100010010 mixed_10101100010010

private theorem check_10101100010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101100010010) (cross:=mixed_10101100010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101100010010) (ps:=profiles) box_10101100010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt194 pt184 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw31,pw55,pw81] (by decide +kernel) (gx:=gap132Cap) (gy:=gap133Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap132) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap133) hp (by decide +kernel) hx hy)

private def box_10101100010011 : RayRectangle := box_1010110001001.half true true

private theorem check_10101100010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100010011 :=
  adaptiveCornerCheck_omitted (r:=box_10101100010011) (main:=2) ![⟨(6655154858678,6655154858699),
    (8553695213410,8553695213437),
    (8655380965571,8655380965596)⟩,⟨(5226462785597,5226462785623),
    (7924470231221,7924470231258),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9248618931175,9248618931191),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001001 :=
  adaptiveCornerCheck_split box_1010110001001 true check_10101100010010 check_10101100010011

private theorem check_101011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000100 :=
  adaptiveCornerCheck_split box_101011000100 false check_1010110001000 check_1010110001001

private def box_101011000101 : RayRectangle := box_10101100010.half true true

private def box_1010110001010 : RayRectangle := box_101011000101.half false false

private def box_10101100010100 : RayRectangle := box_1010110001010.half true false

private def box_101011000101000 : RayRectangle := box_10101100010100.half false false

private def pw868 := cornerPower qLo qHi (97/128:ℚ) (6443323155001,6443323155023) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (33282389/33554432:ℚ) (9871804012930,9871804012933) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (21748053/33554432:ℚ) (5029268135160,5029268135186) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (25700011/33554432:ℚ) (6552922926721,6552922926743) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (29874517/33554432:ℚ) (8318408200572,8318408200586) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw868,pw470,![pw869,pw870,pw871,pw872]⟩

private def pw873 := cornerPower qLo qHi (33483297/33554432:ℚ) (9966419822615,9966419822619) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (21424673/33554432:ℚ) (4911257876773,4911257876800) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (25499103/33554432:ℚ) (6471915886759,6471915886781) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (29551137/33554432:ℚ) (8176145104894,8176145104908) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw868,pw488,![pw873,pw874,pw875,pw876]⟩

private def gap134Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (97/128:ℚ) pw18.cert.values.hi

private theorem gap134 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((97/128:ℚ):ℝ) (gap134Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000101000 : Fin 3 → ℚ := ![(2457/65536:ℚ), (56289/262144:ℚ), (-12705983/16777216:ℚ)]

private def mixed_101011000101000 : ℚ := (51/2048:ℚ)

private def form_101011000101000 : CornerBilinear := cornerBilinearOf 2 shift_101011000101000 mixed_101011000101000

private theorem check_101011000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000101000) (cross:=mixed_101011000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000101000) (ps:=profiles) box_101011000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt111 pt196 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw150,pw44,pw81] (by decide +kernel) (gx:=gap134Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap134) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_101011000101001 : RayRectangle := box_10101100010100.half false true

private theorem check_101011000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000101001 :=
  adaptiveCornerCheck_omitted (r:=box_101011000101001) (main:=2) ![⟨(6496043831467,6496043831489),
    (8502529524126,8502529524154),
    (8553695213410,8553695213437)⟩,⟨(5032896847427,5032896847453),
    (7816141442623,7816141442661),
    (7706736735661,7706736735700)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8264995027534,8264995027548),
    (9248618931175,9248618931191),
    (9392736706477,9392736706490)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100010100 :=
  adaptiveCornerCheck_split box_10101100010100 false check_101011000101000 check_101011000101001

private def box_10101100010101 : RayRectangle := box_1010110001010.half true true

private theorem check_10101100010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100010101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101100010101) (main:=2) ![(165439/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(171751/262144:ℚ), (64759/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001010 :=
  adaptiveCornerCheck_split box_1010110001010 true check_10101100010100 check_10101100010101

private def box_1010110001011 : RayRectangle := box_101011000101.half false true

private theorem check_1010110001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110001011) (main:=2) ![(42747/65536:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(709335/1048576:ℚ), (134555/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000101 :=
  adaptiveCornerCheck_split box_101011000101 false check_1010110001010 check_1010110001011

private theorem check_10101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100010 :=
  adaptiveCornerCheck_split box_10101100010 true check_101011000100 check_101011000101

private def box_10101100011 : RayRectangle := box_1010110001.half false true

private def box_101011000110 : RayRectangle := box_10101100011.half true false

private theorem check_101011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000110 :=
  adaptiveCornerCheck_omitted (r:=box_101011000110) (main:=2) ![⟨(6977617654195,6977617654214),
    (8655380965571,8655380965596),
    (8856253776909,8856253776931)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9053944576526,9053944576545),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101011000111 : RayRectangle := box_10101100011.half true true

private theorem check_101011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011000111) (main:=2) ![(706421/1048576:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (134555/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100011 :=
  adaptiveCornerCheck_split box_10101100011 true check_101011000110 check_101011000111

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_split box_1010110001 false check_10101100010 check_10101100011

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private def box_1010110010 : RayRectangle := box_101011001.half true false

private def box_10101100100 : RayRectangle := box_1010110010.half false false

private def box_101011001000 : RayRectangle := box_10101100100.half true false

private def box_1010110010000 : RayRectangle := box_101011001000.half false false

private def box_10101100100000 : RayRectangle := box_1010110010000.half true false

private def pw877 := cornerPower qLo qHi (33185081/33554432:ℚ) (9826097521711,9826097521715) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (24272185/33554432:ℚ) (5985345990490,5985345990514) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (27632327/33554432:ℚ) (7350827947203,7350827947222) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (30563641/33554432:ℚ) (8624581084528,8624581084539) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw592,pw479,![pw877,pw878,pw879,pw880]⟩

private def pw881 := cornerPower qLo qHi (33244527/33554432:ℚ) (9854010568470,9854010568474) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (24855919/33554432:ℚ) (6215092280032,6215092280055) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (28097169/33554432:ℚ) (7547784222629,7547784222647) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (30623087/33554432:ℚ) (8651183524406,8651183524417) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw768,pw151,![pw881,pw882,pw883,pw884]⟩

private def pw885 := cornerPower qLo qHi (16721079/16777216:ℚ) (9947018668568,9947018668571) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (12264631/16777216:ℚ) (6086132851287,6086132851310) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (13949769/16777216:ℚ) (7463811986407,7463811986424) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (15148215/16777216:ℚ) (8505376505826,8505376505838) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw768,pw479,![pw885,pw886,pw887,pw888]⟩

private def gap135Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) pw55.cert.values.hi

private theorem gap135 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap135Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap136Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-47/64:ℚ) pw497.cert.values.hi

private theorem gap136 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-47/64:ℚ):ℝ) (gap136Cap:ℝ) :=
  momentBlendGap_rational_separated pw497 (B:=(47/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101100100000 : Fin 3 → ℚ := ![(4061/131072:ℚ), (15267/65536:ℚ), (-12490433/16777216:ℚ)]

private def mixed_10101100100000 : ℚ := (65/4096:ℚ)

private def form_10101100100000 : CornerBilinear := cornerBilinearOf 2 shift_10101100100000 mixed_10101100100000

private theorem check_10101100100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101100100000) (cross:=mixed_10101100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101100100000) (ps:=profiles) box_10101100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt198 pt199 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw18,pw78,pw116] (by decide +kernel) (gx:=gap135Cap) (gy:=gap136Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap135) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap136) hp (by decide +kernel) hx hy)

private def box_10101100100001 : RayRectangle := box_1010110010000.half true true

private def box_101011001000010 : RayRectangle := box_10101100100001.half false false

private def pw889 := cornerPower qLo qHi (105/128:ℚ) (7305676926959,7305676926977) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (16656809/16777216:ℚ) (9886489158500,9886489158504) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (12200361/16777216:ℚ) (6035661189591,6035661189615) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (13882967/16777216:ℚ) (7407241095376,7407241095394) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (15215017/16777216:ℚ) (8564901586873,8564901586885) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw889,pw479,![pw890,pw891,pw892,pw893]⟩

private def pw894 := cornerPower qLo qHi (33511743/33554432:ℚ) (9979843114898,9979843114901) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (24074559/33554432:ℚ) (5908289926195,5908289926219) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (27567809/33554432:ℚ) (7323643412376,7323643412394) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (30103871/33554432:ℚ) (8419854850250,8419854850263) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw889,pw461,![pw894,pw895,pw896,pw897]⟩

private def gap137Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (105/128:ℚ) pw55.cert.values.hi

private theorem gap137 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((105/128:ℚ):ℝ) (gap137Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap138Cap : ℚ := cornerBlendUpper qHi (-47/64:ℚ) (-23/32:ℚ) pw69.cert.values.hi

private theorem gap138 : MomentBlendGap criticalQ ((-47/64:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap138Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011001000010 : Fin 3 → ℚ := ![(4133/131072:ℚ), (60449/262144:ℚ), (-6259841/8388608:ℚ)]

private def mixed_101011001000010 : ℚ := (17/1024:ℚ)

private def form_101011001000010 : CornerBilinear := cornerBilinearOf 2 shift_101011001000010 mixed_101011001000010

private theorem check_101011001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011001000010) (cross:=mixed_101011001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011001000010) (ps:=profiles) box_101011001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt198 pt186 pt201 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw18,pw78,pw116] (by decide +kernel) (gx:=gap137Cap) (gy:=gap138Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap137) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap138) hp (by decide +kernel) hx hy)

private def box_101011001000011 : RayRectangle := box_10101100100001.half false true

private theorem check_101011001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001000011) (main:=2) ![(763777/1048576:ℚ), (618193/1048576:ℚ), (1:ℚ)] ![(777891/1048576:ℚ), (643137/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100100001 :=
  adaptiveCornerCheck_split box_10101100100001 false check_101011001000010 check_101011001000011

private theorem check_1010110010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110010000 :=
  adaptiveCornerCheck_split box_1010110010000 true check_10101100100000 check_10101100100001

private def box_1010110010001 : RayRectangle := box_101011001000.half false true

private def box_10101100100010 : RayRectangle := box_1010110010001.half true false

private def box_101011001000100 : RayRectangle := box_10101100100010.half false false

private def box_1010110010001000 : RayRectangle := box_101011001000100.half true false

private def pw898 := cornerPower qLo qHi (33343285/33554432:ℚ) (9900447248880,9900447248884) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (24692533/33554432:ℚ) (6150465121906,6150465121929) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (27998411/33554432:ℚ) (7505779195164,7505779195181) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (30459701/33554432:ℚ) (8578140013302,8578140013314) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw768,pw499,![pw898,pw899,pw900,pw901]⟩

private def pw902 := cornerPower qLo qHi (107/128:ℚ) (7527459094576,7527459094594) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (33373101/33554432:ℚ) (9914482764038,9914482764042) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (24984493/33554432:ℚ) (6266124680695,6266124680717) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (28230739/33554432:ℚ) (7604733453614,7604733453631) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (30489517/33554432:ℚ) (8591452530136,8591452530148) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw902,pw151,![pw903,pw904,pw905,pw906]⟩

private def pw907 := cornerPower qLo qHi (8367961/8388608:ℚ) (9961017185947,9961017185950) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (6205273/8388608:ℚ) (6201295594553,6201295594576) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (7032999/8388608:ℚ) (7562617918198,7562617918215) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (7581529/8388608:ℚ) (8518589376697,8518589376710) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw902,pw499,![pw907,pw908,pw909,pw910]⟩

private def gap139Cap : ℚ := cornerBlendUpper qHi (53/64:ℚ) (107/128:ℚ) pw777.cert.values.hi

private theorem gap139 : MomentBlendGap criticalQ ((53/64:ℚ):ℝ) ((107/128:ℚ):ℝ) (gap139Cap:ℝ) :=
  momentBlendGap_rational_separated pw777 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw911 := cornerPower (2-qHi) (2-qLo) (128/95:ℚ) (11317270514150,11317270514189) (by decide +kernel)

private def gap140Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-95/128:ℚ) pw911.cert.values.hi

private theorem gap140 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-95/128:ℚ):ℝ) (gap140Cap:ℝ) :=
  momentBlendGap_rational_separated pw911 (B:=(95/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110010001000 : Fin 3 → ℚ := ![(1969/65536:ℚ), (7681/32768:ℚ), (-12471875/16777216:ℚ)]

private def mixed_1010110010001000 : ℚ := (15/1024:ℚ)

private def form_1010110010001000 : CornerBilinear := cornerBilinearOf 2 shift_1010110010001000 mixed_1010110010001000

private theorem check_1010110010001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110010001000) (cross:=mixed_1010110010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110010001000) (ps:=profiles) box_1010110010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt199 pt203 pt204 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw18,pw78,pw116] (by decide +kernel) (gx:=gap139Cap) (gy:=gap140Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap139) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap140) hp (by decide +kernel) hx hy)

private def box_1010110010001001 : RayRectangle := box_101011001000100.half true true

private theorem check_1010110010001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110010001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110010001001) (main:=2) ![(775449/1048576:ℚ), (639835/1048576:ℚ), (1:ℚ)] ![(394771/524288:ℚ), (163501/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001000100 :=
  adaptiveCornerCheck_split box_101011001000100 true check_1010110010001000 check_1010110010001001

private def box_101011001000101 : RayRectangle := box_10101100100010.half false true

private theorem check_101011001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001000101) (main:=2) ![(787187/1048576:ℚ), (639835/1048576:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100100010 :=
  adaptiveCornerCheck_split box_10101100100010 false check_101011001000100 check_101011001000101

private def box_10101100100011 : RayRectangle := box_1010110010001.half true true

private theorem check_10101100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101100100011) (main:=2) ![(775449/1048576:ℚ), (618193/1048576:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (643137/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110010001 :=
  adaptiveCornerCheck_split box_1010110010001 true check_10101100100010 check_10101100100011

private theorem check_101011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001000 :=
  adaptiveCornerCheck_split box_101011001000 false check_1010110010000 check_1010110010001

private def box_101011001001 : RayRectangle := box_10101100100.half true true

private theorem check_101011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001001) (main:=2) ![(188043/262144:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (310803/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100100 :=
  adaptiveCornerCheck_split box_10101100100 true check_101011001000 check_101011001001

private def box_10101100101 : RayRectangle := box_1010110010.half false true

private theorem check_10101100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101100101) (main:=2) ![(798991/1048576:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110010 :=
  adaptiveCornerCheck_split box_1010110010 false check_10101100100 check_10101100101

private def box_1010110011 : RayRectangle := box_101011001.half true true

private theorem check_1010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110011) (main:=2) ![(188043/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_split box_101011001 true check_1010110010 check_1010110011

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101101) (main:=2) ![(165439/262144:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010111) (main:=2) ![(423431/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw912 := cornerPower qLo qHi (31955457/33554432:ℚ) (9255312649417,9255312649425) (by decide +kernel)

private def pw913 := cornerPower qLo qHi (13081089/33554432:ℚ) (2246892762160,2246892762186) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (18376191/33554432:ℚ) (3850713337158,3850713337186) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (29858305/33554432:ℚ) (8311254578704,8311254578718) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw7,pw333,![pw912,pw913,pw914,pw915]⟩

private def pw916 := cornerPower qLo qHi (8032205/8388608:ℚ) (9335022046302,9335022046310) (by decide +kernel)

private def pw917 := cornerPower qLo qHi (3837901/8388608:ℚ) (2895695322435,2895695322462) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (5074995/8388608:ℚ) (4508947183127,4508947183154) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (7507917/8388608:ℚ) (8387869462004,8387869462017) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw508,pw7,![pw916,pw917,pw918,pw919]⟩

private def pw920 := cornerPower qLo qHi (32968829/33554432:ℚ) (9724802518559,9724802518563) (by decide +kernel)

private def pw921 := cornerPower qLo qHi (14094461/33554432:ℚ) (2528962423004,2528962423030) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (19459971/33554432:ℚ) (4216825830987,4216825831015) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (28774525/33554432:ℚ) (7838209429202,7838209429218) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw508,pw333,![pw920,pw921,pw922,pw923]⟩

private def gap141Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap141 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap141Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap142Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw45.cert.values.hi

private theorem gap142 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap142Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(64779/1048576:ℚ), (85271/524288:ℚ), (-13217503/16777216:ℚ)]

private def mixed_1011000000 : ℚ := (4225/65536:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt206 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw101,pw167,pw116] (by decide +kernel) (gx:=gap141Cap) (gy:=gap142Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap141) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap142) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private def box_10110000010 : RayRectangle := box_1011000001.half false false

private def pw924 := cornerPower qLo qHi (32461929/33554432:ℚ) (9488886757366,9488886757372) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (13587561/33554432:ℚ) (2386329624158,2386329624184) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (18918295/33554432:ℚ) (4032308149647,4032308149675) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (29316201/33554432:ℚ) (8073359851106,8073359851120) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw517,pw333,![pw924,pw925,pw926,pw927]⟩

private def pw928 := cornerPower qLo qHi (16658343/16777216:ℚ) (9887932291433,9887932291437) (by decide +kernel)

private def pw929 := cornerPower qLo qHi (6172583/16777216:ℚ) (2049865407146,2049865407171) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (9031769/16777216:ℚ) (3747390678340,3747390678367) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (14036903/16777216:ℚ) (7537839358196,7537839358214) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw517,pw312,![pw928,pw929,pw930,pw931]⟩

private def gap143Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap143 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap143Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap144Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw135.cert.values.hi

private theorem gap144 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap144Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000010 : Fin 3 → ℚ := ![(36373/524288:ℚ), (9297/65536:ℚ), (-13373457/16777216:ℚ)]

private def mixed_10110000010 : ℚ := (2651/32768:ℚ)

private def form_10110000010 : CornerBilinear := cornerBilinearOf 2 shift_10110000010 mixed_10110000010

private theorem check_10110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000010) (cross:=mixed_10110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000010) (ps:=profiles) box_10110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt206 pt71 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw71,pw17,pw81] (by decide +kernel) (gx:=gap143Cap) (gy:=gap144Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap143) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap144) hp (by decide +kernel) hx hy)

private def box_10110000011 : RayRectangle := box_1011000001.half false true

private def box_101100000110 : RayRectangle := box_10110000011.half true false

private def pw932 := cornerPower qLo qHi (16443825/16777216:ℚ) (9686877397996,9686877398001) (by decide +kernel)

private def pw933 := cornerPower qLo qHi (6482353/16777216:ℚ) (2215290804774,2215290804799) (by decide +kernel)

private def pw934 := cornerPower qLo qHi (9246287/16777216:ℚ) (3889438858058,3889438858085) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (14346673/16777216:ℚ) (7803189703341,7803189703357) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw517,pw342,![pw932,pw933,pw934,pw935]⟩

private def pw936 := cornerPower qLo qHi (33393361/33554432:ℚ) (9924024096550,9924024096554) (by decide +kernel)

private def pw937 := cornerPower qLo qHi (13470417/33554432:ℚ) (2353803662010,2353803662036) (by decide +kernel)

private def pw938 := cornerPower qLo qHi (19035439/33554432:ℚ) (4071953833908,4071953833935) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (28150481/33554432:ℚ) (7570495510628,7570495510645) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw508,pw342,![pw936,pw937,pw938,pw939]⟩

private def gap145Cap : ℚ := cornerBlendUpper qHi (17/32:ℚ) (9/16:ℚ) pw32.cert.values.hi

private theorem gap145 : MomentBlendGap criticalQ ((17/32:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap145Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap146Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw71.cert.values.hi

private theorem gap146 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap146Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000110 : Fin 3 → ℚ := ![(17017/262144:ℚ), (39177/262144:ℚ), (-13310489/16777216:ℚ)]

private def mixed_101100000110 : ℚ := (1189/16384:ℚ)

private def form_101100000110 : CornerBilinear := cornerBilinearOf 2 shift_101100000110 mixed_101100000110

private theorem check_101100000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000110) (cross:=mixed_101100000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000110) (ps:=profiles) box_101100000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt209 pt211 pt208 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw45,pw17,pw86] (by decide +kernel) (gx:=gap145Cap) (gy:=gap146Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap145) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap146) hp (by decide +kernel) hx hy)

private def box_101100000111 : RayRectangle := box_10110000011.half true true

private theorem check_101100000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000111 :=
  adaptiveCornerCheck_omitted (r:=box_101100000111) (main:=2) ![⟨(3842044763828,3842044763856),
    (6907329645557,6907329645606),
    (7142184228789,7142184228836)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000011 :=
  adaptiveCornerCheck_split box_10110000011 true check_101100000110 check_101100000111

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_split box_1011000001 false check_10110000010 check_10110000011

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private def box_10110000100 : RayRectangle := box_1011000010.half false false

private def pw940 := cornerPower qLo qHi (2039879/2097152:ℚ) (9570619062351,9570619062357) (by decide +kernel)

private def pw941 := cornerPower qLo qHi (991303/2097152:ℚ) (3049411079892,3049411079919) (by decide +kernel)

private def pw942 := cornerPower qLo qHi (1302457/2097152:ℚ) (4700286509048,4700286509075) (by decide +kernel)

private def pw943 := cornerPower qLo qHi (1843271/2097152:ℚ) (8150374464880,8150374464895) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw547,pw7,![pw940,pw941,pw942,pw943]⟩

private def pw944 := cornerPower qLo qHi (16738063/16777216:ℚ) (9963036974723,9963036974726) (by decide +kernel)

private def pw945 := cornerPower qLo qHi (7300879/16777216:ℚ) (2674743428008,2674743428035) (by decide +kernel)

private def pw946 := cornerPower qLo qHi (10000625/16777216:ℚ) (4404234268048,4404234268075) (by decide +kernel)

private def pw947 := cornerPower qLo qHi (14116623/16777216:ℚ) (7605803854241,7605803854258) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw547,pw333,![pw944,pw945,pw946,pw947]⟩

private def gap147Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw80.cert.values.hi

private theorem gap147 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap147Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000100 : Fin 3 → ℚ := ![(7655/131072:ℚ), (173521/1048576:ℚ), (-3296413/4194304:ℚ)]

private def mixed_10110000100 : ℚ := (1947/32768:ℚ)

private def form_10110000100 : CornerBilinear := cornerBilinearOf 2 shift_10110000100 mixed_10110000100

private theorem check_10110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000100) (cross:=mixed_10110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000100) (ps:=profiles) box_10110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt207 pt208 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw16,pw167,pw81] (by decide +kernel) (gx:=gap147Cap) (gy:=gap142Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap147) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap142) hp (by decide +kernel) hx hy)

private def box_10110000101 : RayRectangle := box_1011000010.half false true

private def box_101100001010 : RayRectangle := box_10110000101.half true false

private def box_1011000010100 : RayRectangle := box_101100001010.half false false

private def pw948 := cornerPower qLo qHi (33055675/33554432:ℚ) (9765435663021,9765435663026) (by decide +kernel)

private def pw949 := cornerPower qLo qHi (15229883/33554432:ℚ) (2859389675599,2859389675626) (by decide +kernel)

private def pw950 := cornerPower qLo qHi (20421701/33554432:ℚ) (4551873575322,4551873575349) (by decide +kernel)

private def pw951 := cornerPower qLo qHi (28861371/33554432:ℚ) (7875737873204,7875737873220) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw547,pw360,![pw948,pw949,pw950,pw951]⟩

private def pw952 := cornerPower qLo qHi (8223197/8388608:ℚ) (9689276141969,9689276141974) (by decide +kernel)

private def pw953 := cornerPower qLo qHi (4028893/8388608:ℚ) (3127395733195,3127395733222) (by decide +kernel)

private def pw954 := cornerPower qLo qHi (5277219/8388608:ℚ) (4797016001731,4797016001757) (by decide +kernel)

private def pw955 := cornerPower qLo qHi (7305693/8388608:ℚ) (8032617871270,8032617871285) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw571,pw7,![pw952,pw953,pw954,pw955]⟩

private def pw956 := cornerPower qLo qHi (33309953/33554432:ℚ) (9884765309233,9884765309237) (by decide +kernel)

private def pw957 := cornerPower qLo qHi (15484161/33554432:ℚ) (2935424986024,2935424986052) (by decide +kernel)

private def pw958 := cornerPower qLo qHi (20691711/33554432:ℚ) (4647630523376,4647630523403) (by decide +kernel)

private def pw959 := cornerPower qLo qHi (28591361/33554432:ℚ) (7759276580225,7759276580241) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw571,pw360,![pw956,pw957,pw958,pw959]⟩

private def gap148Cap : ℚ := cornerBlendUpper qHi (19/32:ℚ) (39/64:ℚ) pw17.cert.values.hi

private theorem gap148 : MomentBlendGap criticalQ ((19/32:ℚ):ℝ) ((39/64:ℚ):ℝ) (gap148Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap149Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw101.cert.values.hi

private theorem gap149 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap149Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000010100 : Fin 3 → ℚ := ![(3639/65536:ℚ), (89729/524288:ℚ), (-1641785/2097152:ℚ)]

private def mixed_1011000010100 : ℚ := (223/4096:ℚ)

private def form_1011000010100 : CornerBilinear := cornerBilinearOf 2 shift_1011000010100 mixed_1011000010100

private theorem check_1011000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000010100) (cross:=mixed_1011000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000010100) (ps:=profiles) box_1011000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt213 pt215 pt216 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw16,pw150,pw81] (by decide +kernel) (gx:=gap148Cap) (gy:=gap149Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap148) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap149) hp (by decide +kernel) hx hy)

private def box_1011000010101 : RayRectangle := box_101100001010.half false true

private def box_10110000101010 : RayRectangle := box_1011000010101.half true false

private def pw960 := cornerPower qLo qHi (31/64:ℚ) (3169748692871,3169748692899) (by decide +kernel)

private def pw961 := cornerPower qLo qHi (8275257/8388608:ℚ) (9786680079881,9786680079885) (by decide +kernel)

private def pw962 := cornerPower qLo qHi (3949881/8388608:ℚ) (3030745246830,3030745246857) (by decide +kernel)

private def pw963 := cornerPower qLo qHi (5225159/8388608:ℚ) (4722227887076,4722227887103) (by decide +kernel)

private def pw964 := cornerPower qLo qHi (7226681/8388608:ℚ) (7895362383257,7895362383273) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw571,pw960,![pw961,pw962,pw963,pw964]⟩

private def pw965 := cornerPower qLo qHi (33355605/33554432:ℚ) (9906245847631,9906245847635) (by decide +kernel)

private def pw966 := cornerPower qLo qHi (16054101/33554432:ℚ) (3108509674163,3108509674190) (by decide +kernel)

private def pw967 := cornerPower qLo qHi (21170347/33554432:ℚ) (4819175755211,4819175755238) (by decide +kernel)

private def pw968 := cornerPower qLo qHi (28637013/33554432:ℚ) (7778922299320,7778922299336) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw433,pw960,![pw965,pw966,pw967,pw968]⟩

private def gap150Cap : ℚ := cornerBlendUpper qHi (39/64:ℚ) (5/8:ℚ) pw580.cert.values.hi

private theorem gap150 : MomentBlendGap criticalQ ((39/64:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap150Cap:ℝ) :=
  momentBlendGap_rational_separated pw580 (B:=(39/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw969 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def gap151Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-31/64:ℚ) pw969.cert.values.hi

private theorem gap151 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-31/64:ℚ):ℝ) (gap151Cap:ℝ) :=
  momentBlendGap_rational_separated pw969 (B:=(31/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000101010 : Fin 3 → ℚ := ![(14139/262144:ℚ), (11409/65536:ℚ), (-13107057/16777216:ℚ)]

private def mixed_10110000101010 : ℚ := (53/1024:ℚ)

private def form_10110000101010 : CornerBilinear := cornerBilinearOf 2 shift_10110000101010 mixed_10110000101010

private theorem check_10110000101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000101010) (cross:=mixed_10110000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000101010) (ps:=profiles) box_10110000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt216 pt218 pt98 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw16,pw150,pw86] (by decide +kernel) (gx:=gap150Cap) (gy:=gap151Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap150) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap151) hp (by decide +kernel) hx hy)

private def box_10110000101011 : RayRectangle := box_1011000010101.half true true

private theorem check_10110000101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000101011 :=
  adaptiveCornerCheck_omitted (r:=box_10110000101011) (main:=2) ![⟨(4653920894091,4653920894118),
    (7484547983565,7484547983607),
    (7596218781107,7596218781148)⟩,⟨(3089100635975,3089100636003),
    (6543997301413,6543997301466),
    (6419674209098,6419674209153)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9053944576526,9053944576545),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010101 :=
  adaptiveCornerCheck_split box_1011000010101 true check_10110000101010 check_10110000101011

private theorem check_101100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001010 :=
  adaptiveCornerCheck_split box_101100001010 false check_1011000010100 check_1011000010101

private def box_101100001011 : RayRectangle := box_10110000101.half true true

private theorem check_101100001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001011 :=
  adaptiveCornerCheck_omitted (r:=box_101100001011) (main:=2) ![⟨(4560896427484,4560896427511),
    (7371682281898,7371682281942),
    (7596218781107,7596218781148)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000101 :=
  adaptiveCornerCheck_split box_10110000101 true check_101100001010 check_101100001011

private theorem check_1011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010 :=
  adaptiveCornerCheck_split box_1011000010 false check_10110000100 check_10110000101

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

private def box_101100010 : RayRectangle := box_10110001.half true false

private theorem check_101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100010 :=
  adaptiveCornerCheck_omitted (r:=box_101100010) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101100011 : RayRectangle := box_10110001.half true true

private theorem check_101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100011) (main:=2) ![(494319/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_split box_10110001 true check_101100010 check_101100011

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private def box_10110010 : RayRectangle := box_1011001.half false false

private def box_101100100 : RayRectangle := box_10110010.half true false

private theorem check_101100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100100 :=
  adaptiveCornerCheck_omitted (r:=box_101100100) (main:=2) ![⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101100101 : RayRectangle := box_10110010.half true true

private theorem check_101100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100101) (main:=2) ![(345901/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110010 :=
  adaptiveCornerCheck_split box_10110010 true check_101100100 check_101100101

private def box_10110011 : RayRectangle := box_1011001.half false true

private theorem check_10110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110011) (main:=2) ![(494319/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_split box_1011001 false check_10110010 check_10110011

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101101) (main:=2) ![(165439/262144:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(1:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw970 := cornerPower qLo qHi (32250683/33554432:ℚ) (9391203465010,9391203465017) (by decide +kernel)

private def pw971 := cornerPower qLo qHi (2352325/33554432:ℚ) (148099285841,148099285848) (by decide +kernel)

private def pw972 := cornerPower qLo qHi (1303749/33554432:ℚ) (58119489120,58119489125) (by decide +kernel)

private def pw973 := cornerPower qLo qHi (31202107/33554432:ℚ) (8911875723353,8911875723363) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw3,pw115,![pw970,pw971,pw972,pw973]⟩

private def pw974 := cornerPower qLo qHi (16517657/16777216:ℚ) (9755903632292,9755903632297) (by decide +kernel)

private def pw975 := cornerPower qLo qHi (783847/16777216:ℚ) (77844058188,77844058194) (by decide +kernel)

private def pw976 := cornerPower qLo qHi (15469081/16777216:ℚ) (8792685530792,8792685530802) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw115,pw115,![pw974,pw975,pw975,pw976]⟩

private def shift_110000000000 : Fin 3 → ℚ := ![(-11281/262144:ℚ), (130423/524288:ℚ), (-7539801/8388608:ℚ)]

private def mixed_110000000000 : ℚ := (-237781/16384:ℚ)

private def form_110000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000 mixed_110000000000

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000) (cross:=mixed_110000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000) (ps:=profiles) box_110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt220 pt44 pt221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw243,pw243,pw61] (by decide +kernel) (gx:=gap18Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw977 := cornerPower qLo qHi (2037277/2097152:ℚ) (9551277131688,9551277131694) (by decide +kernel)

private def pw978 := cornerPower qLo qHi (125411/2097152:ℚ) (115113018414,115113018421) (by decide +kernel)

private def pw979 := cornerPower qLo qHi (92643/2097152:ℚ) (71230400463,71230400468) (by decide +kernel)

private def pw980 := cornerPower qLo qHi (1938973/2097152:ℚ) (8831187663105,8831187663115) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw144,pw115,![pw977,pw978,pw979,pw980]⟩

private def pw981 := cornerPower qLo qHi (33096717/33554432:ℚ) (9784659972848,9784659972852) (by decide +kernel)

private def pw982 := cornerPower qLo qHi (2554867/33554432:ℚ) (168813475329,168813475336) (by decide +kernel)

private def pw983 := cornerPower qLo qHi (982003/33554432:ℚ) (37088796677,37088796681) (by decide +kernel)

private def pw984 := cornerPower qLo qHi (30475277/33554432:ℚ) (8585093575926,8585093575938) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw144,pw99,![pw981,pw982,pw983,pw984]⟩

private def gap152Cap : ℚ := 4*(pw244.cert.values.hi)

private theorem gap152 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap152Cap:ℝ) :=
  momentBlendGap_rational_uniform pw244 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010 : Fin 3 → ℚ := ![(-10653/32768:ℚ), (1399/32768:ℚ), (-14971563/16777216:ℚ)]

private def mixed_1100000000010 : ℚ := (1619/8192:ℚ)

private def form_1100000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010 mixed_1100000000010

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010) (cross:=mixed_1100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010) (ps:=profiles) box_1100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt220 pt24 pt222 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw243,pw102,pw116] (by decide +kernel) (gx:=gap152Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap152) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def pw985 := cornerPower qLo qHi (33425533/33554432:ℚ) (9939182277000,9939182277004) (by decide +kernel)

private def pw986 := cornerPower qLo qHi (2226051/33554432:ℚ) (135698095799,135698095806) (by decide +kernel)

private def pw987 := cornerPower qLo qHi (1177475/33554432:ℚ) (49453770865,49453770870) (by decide +kernel)

private def pw988 := cornerPower qLo qHi (30279805/33554432:ℚ) (8497980231367,8497980231379) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw115,pw99,![pw985,pw986,pw987,pw988]⟩

private def gap153Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw245.cert.values.hi

private theorem gap153 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap153Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000011 : Fin 3 → ℚ := ![(-71701/65536:ℚ), (-86063/524288:ℚ), (-14769983/16777216:ℚ)]

private def mixed_1100000000011 : ℚ := (55033/4096:ℚ)

private def form_1100000000011 : CornerBilinear := cornerBilinearOf 2 shift_1100000000011 mixed_1100000000011

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011) (cross:=mixed_1100000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011) (ps:=profiles) box_1100000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt222 pt223 pt221 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw243,pw102,pw116] (by decide +kernel) (gx:=gap153Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap153) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def pw989 := cornerPower qLo qHi (16319921/16777216:ℚ) (9571445430003,9571445430009) (by decide +kernel)

private def pw990 := cornerPower qLo qHi (719439/16777216:ℚ) (67952541868,67952541873) (by decide +kernel)

private def pw991 := cornerPower qLo qHi (981583/16777216:ℚ) (111190973750,111190973756) (by decide +kernel)

private def pw992 := cornerPower qLo qHi (15533489/16777216:ℚ) (8850781243988,8850781243998) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw115,pw144,![pw989,pw990,pw991,pw992]⟩

private def pw993 := cornerPower qLo qHi (33320397/33554432:ℚ) (9889677984078,9889677984082) (by decide +kernel)

private def pw994 := cornerPower qLo qHi (758323/33554432:ℚ) (24621646610,24621646614) (by decide +kernel)

private def pw995 := cornerPower qLo qHi (2331187/33554432:ℚ) (145995535660,145995535667) (by decide +kernel)

private def pw996 := cornerPower qLo qHi (30698957/33554432:ℚ) (8685179704070,8685179704081) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw99,pw144,![pw993,pw994,pw995,pw996]⟩

private def shift_1100000000100 : Fin 3 → ℚ := ![(24157/262144:ℚ), (230551/262144:ℚ), (-7575239/8388608:ℚ)]

private def mixed_1100000000100 : ℚ := (-204581/8192:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt225 pt45 pt226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw243,pw116] (by decide +kernel) (gx:=gap19Cap) (gy:=gap152Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap152) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def pw997 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw998 := cornerPower qLo qHi (32980161/33554432:ℚ) (9730100939788,9730100939793) (by decide +kernel)

private def pw999 := cornerPower qLo qHi (1098559/33554432:ℚ) (44304431983,44304431988) (by decide +kernel)

private def pw1000 := cornerPower qLo qHi (2147135/33554432:ℚ) (128152848459,128152848466) (by decide +kernel)

private def pw1001 := cornerPower qLo qHi (30883009/33554432:ℚ) (8767854851150,8767854851161) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw997,pw144,![pw998,pw999,pw1000,pw1001]⟩

private def pw1002 := cornerPower qLo qHi (33316087/33554432:ℚ) (9887650526321,9887650526325) (by decide +kernel)

private def pw1003 := cornerPower qLo qHi (1286921/33554432:ℚ) (56934992832,56934992837) (by decide +kernel)

private def pw1004 := cornerPower qLo qHi (1811209/33554432:ℚ) (97862012414,97862012420) (by decide +kernel)

private def pw1005 := cornerPower qLo qHi (30694647/33554432:ℚ) (8683247141269,8683247141280) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw997,pw115,![pw1002,pw1003,pw1004,pw1005]⟩

private def gap154Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw117.cert.values.hi

private theorem gap154 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap154Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010 : Fin 3 → ℚ := ![(-137721/262144:ℚ), (-63105/65536:ℚ), (-458357/524288:ℚ)]

private def mixed_11000000001010 : ℚ := (29773/2048:ℚ)

private def form_11000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010 mixed_11000000001010

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010) (cross:=mixed_11000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010) (ps:=profiles) box_11000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt225 pt221 pt227 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw243,pw116] (by decide +kernel) (gx:=gap154Cap) (gy:=gap153Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap154) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap153) hp (by decide +kernel) hx hy)

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private def box_110000000010110 : RayRectangle := box_11000000001011.half true false

private def pw1006 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw1007 := cornerPower qLo qHi (1037481/1048576:ℚ) (9832814623554,9832814623558) (by decide +kernel)

private def pw1008 := cornerPower qLo qHi (35671/1048576:ℚ) (47078641569,47078641574) (by decide +kernel)

private def pw1009 := cornerPower qLo qHi (60247/1048576:ℚ) (108042173363,108042173369) (by decide +kernel)

private def pw1010 := cornerPower qLo qHi (963753/1048576:ℚ) (8748552729912,8748552729923) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw997,pw1006,![pw1007,pw1008,pw1009,pw1010]⟩

private def pw1011 := cornerPower qLo qHi (33452409/33554432:ℚ) (9951851735354,9951851735358) (by decide +kernel)

private def pw1012 := cornerPower qLo qHi (888455/33554432:ℚ) (31647013200,31647013204) (by decide +kernel)

private def pw1013 := cornerPower qLo qHi (2199175/33554432:ℚ) (133110577842,133110577849) (by decide +kernel)

private def pw1014 := cornerPower qLo qHi (30568825/33554432:ℚ) (8626899751885,8626899751896) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw99,pw1006,![pw1011,pw1012,pw1013,pw1014]⟩

private def pw1015 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap155Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw1015.cert.values.hi

private theorem gap155 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap155Cap:ℝ) :=
  momentBlendGap_rational_separated pw1015 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap156Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw245.cert.values.hi

private theorem gap156 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap156Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010110 : Fin 3 → ℚ := ![(-126265/131072:ℚ), (-43727/16384:ℚ), (-14220461/16777216:ℚ)]

private def mixed_110000000010110 : ℚ := (87219/2048:ℚ)

private def form_110000000010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010110 mixed_110000000010110

private theorem check_110000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010110) (cross:=mixed_110000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010110) (ps:=profiles) box_110000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt227 pt229 pt226 pt230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw243,pw116] (by decide +kernel) (gx:=gap155Cap) (gy:=gap156Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap155) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap156) hp (by decide +kernel) hx hy)

private def box_110000000010111 : RayRectangle := box_11000000001011.half true true

private def box_1100000000101110 : RayRectangle := box_110000000010111.half false false

private def pw1016 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw1017 := cornerPower qLo qHi (4166043/4194304:ℚ) (9893416717337,9893416717341) (by decide +kernel)

private def pw1018 := cornerPower qLo qHi (126565/4194304:ℚ) (38932129228,38932129232) (by decide +kernel)

private def pw1019 := cornerPower qLo qHi (257637/4194304:ℚ) (120109549292,120109549298) (by decide +kernel)

private def pw1020 := cornerPower qLo qHi (3838363/4194304:ℚ) (8688743479035,8688743479046) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw1016,pw1006,![pw1017,pw1018,pw1019,pw1020]⟩

private def pw1021 := cornerPower qLo qHi (16724907/16777216:ℚ) (9950628181754,9950628181758) (by decide +kernel)

private def pw1022 := cornerPower qLo qHi (576597/16777216:ℚ) (47847205496,47847205501) (by decide +kernel)

private def pw1023 := cornerPower qLo qHi (969813/16777216:ℚ) (109085210101,109085210107) (by decide +kernel)

private def pw1024 := cornerPower qLo qHi (15283115/16777216:ℚ) (8625739047631,8625739047643) (by decide +kernel)

private def pt232 : CornerPoint qLo qHi := ⟨pw1016,pw115,![pw1021,pw1022,pw1023,pw1024]⟩

private def gap157Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw1015.cert.values.hi

private theorem gap157 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap157Cap:ℝ) :=
  momentBlendGap_rational_separated pw1015 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1025 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap158Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw1025.cert.values.hi

private theorem gap158 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap158Cap:ℝ) :=
  momentBlendGap_rational_separated pw1025 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101110 : Fin 3 → ℚ := ![(16445/131072:ℚ), (43027/131072:ℚ), (-15384329/16777216:ℚ)]

private def mixed_1100000000101110 : ℚ := (-4775/1024:ℚ)

private def form_1100000000101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101110 mixed_1100000000101110

private theorem check_1100000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101110) (cross:=mixed_1100000000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101110) (ps:=profiles) box_1100000000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt229 pt228 pt231 pt232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw102,pw116] (by decide +kernel) (gx:=gap157Cap) (gy:=gap158Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap157) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap158) hp (by decide +kernel) hx hy)

private def box_1100000000101111 : RayRectangle := box_110000000010111.half false true

private def box_11000000001011110 : RayRectangle := box_1100000000101111.half true false

private def pw1026 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw1027 := cornerPower qLo qHi (16694853/16777216:ℚ) (9922302544543,9922302544547) (by decide +kernel)

private def pw1028 := cornerPower qLo qHi (541115/16777216:ℚ) (43265214944,43265214949) (by decide +kernel)

private def pw1029 := cornerPower qLo qHi (999867/16777216:ℚ) (114491523832,114491523838) (by decide +kernel)

private def pw1030 := cornerPower qLo qHi (15318597/16777216:ℚ) (8657500929441,8657500929453) (by decide +kernel)

private def pt233 : CornerPoint qLo qHi := ⟨pw1016,pw1026,![pw1027,pw1028,pw1029,pw1030]⟩

private def pw1031 := cornerPower qLo qHi (8379079/8388608:ℚ) (9982001675386,9982001675389) (by decide +kernel)

private def pw1032 := cornerPower qLo qHi (238905/8388608:ℚ) (35521922782,35521922786) (by decide +kernel)

private def pw1033 := cornerPower qLo qHi (533817/8388608:ℚ) (127032054720,127032054727) (by decide +kernel)

private def pw1034 := cornerPower qLo qHi (7625415/8388608:ℚ) (8596876429467,8596876429479) (by decide +kernel)

private def pt234 : CornerPoint qLo qHi := ⟨pw99,pw1026,![pw1031,pw1032,pw1033,pw1034]⟩

private def pw1035 := cornerPower (2-qHi) (2-qLo) (128/7:ℚ) (33405946333373,33405946334411) (by decide +kernel)

private def gap159Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (1/16:ℚ) pw1035.cert.values.hi

private theorem gap159 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap159Cap:ℝ) :=
  momentBlendGap_rational_separated pw1035 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1036 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap160Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw1025.cert.values.hi

private theorem gap160 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap160Cap:ℝ) :=
  momentBlendGap_rational_separated pw1025 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001011110 : Fin 3 → ℚ := ![(22277/131072:ℚ), (21989/65536:ℚ), (-15421391/16777216:ℚ)]

private def mixed_11000000001011110 : ℚ := (-2545/512:ℚ)

private def form_11000000001011110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001011110 mixed_11000000001011110

private theorem check_11000000001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001011110) (cross:=mixed_11000000001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001011110) (ps:=profiles) box_11000000001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt231 pt233 pt230 pt234 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw243,pw116] (by decide +kernel) (gx:=gap159Cap) (gy:=gap160Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap159) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap160) hp (by decide +kernel) hx hy)

private def box_11000000001011111 : RayRectangle := box_1100000000101111.half true true

private theorem check_11000000001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001011111) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8643225937030,8643225937042),
    (9440428223900,9440428223913),
    (9511646768878,9511646768889)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101111 :=
  adaptiveCornerCheck_split box_1100000000101111 true check_11000000001011110 check_11000000001011111

private theorem check_110000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111 :=
  adaptiveCornerCheck_split box_110000000010111 false check_1100000000101110 check_1100000000101111

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_split box_11000000001011 true check_110000000010110 check_110000000010111

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def box_1100000000110 : RayRectangle := box_110000000011.half false false

private def box_11000000001100 : RayRectangle := box_1100000000110.half true false

private def box_110000000011000 : RayRectangle := box_11000000001100.half false false

private def pw1037 := cornerPower qLo qHi (16619113/16777216:ℚ) (9851050530650,9851050530654) (by decide +kernel)

private def pw1038 := cornerPower qLo qHi (944535/16777216:ℚ) (104613188287,104613188293) (by decide +kernel)

private def pw1039 := cornerPower qLo qHi (682391/16777216:ℚ) (62490482772,62490482777) (by decide +kernel)

private def pw1040 := cornerPower qLo qHi (15308393/16777216:ℚ) (8648362356787,8648362356799) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw115,pw997,![pw1037,pw1038,pw1039,pw1040]⟩

private def pw1041 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw1042 := cornerPower qLo qHi (33177875/33554432:ℚ) (9822715909110,9822715909114) (by decide +kernel)

private def pw1043 := cornerPower qLo qHi (1425133/33554432:ℚ) (66926585808,66926585814) (by decide +kernel)

private def pw1044 := cornerPower qLo qHi (1687277/33554432:ℚ) (87463235616,87463235622) (by decide +kernel)

private def pw1045 := cornerPower qLo qHi (30818579/33554432:ℚ) (8738880367450,8738880367461) (by decide +kernel)

private def pt236 : CornerPoint qLo qHi := ⟨pw1041,pw115,![pw1042,pw1043,pw1044,pw1045]⟩

private def pw1046 := cornerPower qLo qHi (4173635/4194304:ℚ) (9922007701549,9922007701552) (by decide +kernel)

private def pw1047 := cornerPower qLo qHi (217277/4194304:ℚ) (91685163884,91685163890) (by decide +kernel)

private def pw1048 := cornerPower qLo qHi (184509/4194304:ℚ) (70757543835,70757543840) (by decide +kernel)

private def pw1049 := cornerPower qLo qHi (3813187/4194304:ℚ) (8598590113590,8598590113601) (by decide +kernel)

private def pt237 : CornerPoint qLo qHi := ⟨pw1041,pw997,![pw1046,pw1047,pw1048,pw1049]⟩

private def gap161Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw117.cert.values.hi

private theorem gap161 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap161Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000011000 : Fin 3 → ℚ := ![(5097/131072:ℚ), (23101/65536:ℚ), (-7674187/8388608:ℚ)]

private def mixed_110000000011000 : ℚ := (-8293/2048:ℚ)

private def form_110000000011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000011000 mixed_110000000011000

private theorem check_110000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011000) (cross:=mixed_110000000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011000) (ps:=profiles) box_110000000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt221 pt235 pt236 pt237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw102,pw116] (by decide +kernel) (gx:=gap161Cap) (gy:=gap154Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap161) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap154) hp (by decide +kernel) hx hy)

private def box_110000000011001 : RayRectangle := box_11000000001100.half false true

private def box_1100000000110010 : RayRectangle := box_110000000011001.half true false

private def pw1050 := cornerPower qLo qHi (33285581/33554432:ℚ) (9873304651444,9873304651448) (by decide +kernel)

private def pw1051 := cornerPower qLo qHi (1579571/33554432:ℚ) (78780865325,78780865330) (by decide +kernel)

private def pw1052 := cornerPower qLo qHi (30664141/33554432:ℚ) (8669573080732,8669573080744) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw1041,pw1041,![pw1050,pw1051,pw1051,pw1052]⟩

private def pw1053 := cornerPower qLo qHi (33428159/33554432:ℚ) (9940419921758,9940419921761) (by decide +kernel)

private def pw1054 := cornerPower qLo qHi (1436993/33554432:ℚ) (67811500792,67811500797) (by decide +kernel)

private def pw1055 := cornerPower qLo qHi (1699137/33554432:ℚ) (88439649413,88439649418) (by decide +kernel)

private def pw1056 := cornerPower qLo qHi (30544575/33554432:ℚ) (8616055341328,8616055341340) (by decide +kernel)

private def pt239 : CornerPoint qLo qHi := ⟨pw997,pw1041,![pw1053,pw1054,pw1055,pw1056]⟩

private def pw1057 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap162Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw1057.cert.values.hi

private theorem gap162 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap162Cap:ℝ) :=
  momentBlendGap_rational_separated pw1057 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000110010 : Fin 3 → ℚ := ![(2581/32768:ℚ), (11299/32768:ℚ), (-15366095/16777216:ℚ)]

private def mixed_1100000000110010 : ℚ := (-2183/512:ℚ)

private def form_1100000000110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000110010 mixed_1100000000110010

private theorem check_1100000000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000110010) (cross:=mixed_1100000000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000110010) (ps:=profiles) box_1100000000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt236 pt238 pt228 pt239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw102,pw116] (by decide +kernel) (gx:=gap162Cap) (gy:=gap161Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap162) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap161) hp (by decide +kernel) hx hy)

private def box_1100000000110011 : RayRectangle := box_110000000011001.half true true

private theorem check_1100000000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000110011) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9440428223900,9440428223913),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011001 :=
  adaptiveCornerCheck_split box_110000000011001 true check_1100000000110010 check_1100000000110011

private theorem check_11000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001100 :=
  adaptiveCornerCheck_split box_11000000001100 false check_110000000011000 check_110000000011001

private def box_11000000001101 : RayRectangle := box_1100000000110.half true true

private theorem check_11000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001101) (main:=2) ![(1/256:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110 :=
  adaptiveCornerCheck_split box_1100000000110 true check_11000000001100 check_11000000001101

private def box_1100000000111 : RayRectangle := box_110000000011.half false true

private def box_11000000001110 : RayRectangle := box_1100000000111.half true false

private def box_110000000011100 : RayRectangle := box_11000000001110.half false false

private def box_1100000000111000 : RayRectangle := box_110000000011100.half true false

private def box_11000000001110000 : RayRectangle := box_1100000000111000.half false false

private def pw1058 := cornerPower qLo qHi (13/256:ℚ) (88835878933,88835878939) (by decide +kernel)

private def pw1059 := cornerPower qLo qHi (33383521/33554432:ℚ) (9919389581096,9919389581099) (by decide +kernel)

private def pw1060 := cornerPower qLo qHi (1219487/33554432:ℚ) (52279476137,52279476142) (by decide +kernel)

private def pw1061 := cornerPower qLo qHi (1874847/33554432:ℚ) (103367555118,103367555124) (by decide +kernel)

private def pw1062 := cornerPower qLo qHi (30631009/33554432:ℚ) (8654730949584,8654730949595) (by decide +kernel)

private def pt240 : CornerPoint qLo qHi := ⟨pw1058,pw115,![pw1059,pw1060,pw1061,pw1062]⟩

private def pw1063 := cornerPower qLo qHi (33497837/33554432:ℚ) (9973280223792,9973280223795) (by decide +kernel)

private def pw1064 := cornerPower qLo qHi (1367315/33554432:ℚ) (62674407619,62674407624) (by decide +kernel)

private def pw1065 := cornerPower qLo qHi (1760531/33554432:ℚ) (93557724928,93557724934) (by decide +kernel)

private def pw1066 := cornerPower qLo qHi (30483181/33554432:ℚ) (8588622938179,8588622938191) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw1058,pw1041,![pw1063,pw1064,pw1065,pw1066]⟩

private def gap163Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (13/256:ℚ) pw1015.cert.values.hi

private theorem gap163 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((13/256:ℚ):ℝ) (gap163Cap:ℝ) :=
  momentBlendGap_rational_separated pw1015 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001110000 : Fin 3 → ℚ := ![(3539/32768:ℚ), (5741/16384:ℚ), (-15389087/16777216:ℚ)]

private def mixed_11000000001110000 : ℚ := (-561/128:ℚ)

private def form_11000000001110000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001110000 mixed_11000000001110000

private theorem check_11000000001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001110000) (cross:=mixed_11000000001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001110000) (ps:=profiles) box_11000000001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt228 pt239 pt240 pt241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw102,pw102,pw116] (by decide +kernel) (gx:=gap163Cap) (gy:=gap161Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap163) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap161) hp (by decide +kernel) hx hy)

private def box_11000000001110001 : RayRectangle := box_1100000000111000.half false true

private theorem check_11000000001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001110001) (main:=2) ![(4453/524288:ℚ), (1/256:ℚ), (1:ℚ)] ![(5263/524288:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000111000 :=
  adaptiveCornerCheck_split box_1100000000111000 false check_11000000001110000 check_11000000001110001

private def box_1100000000111001 : RayRectangle := box_110000000011100.half true true

private theorem check_1100000000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000111001) (main:=2) ![(1959/262144:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(5263/524288:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011100 :=
  adaptiveCornerCheck_split box_110000000011100 true check_1100000000111000 check_1100000000111001

private def box_110000000011101 : RayRectangle := box_11000000001110.half false true

private theorem check_110000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000011101) (main:=2) ![(2507/262144:ℚ), (1/256:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001110 :=
  adaptiveCornerCheck_split box_11000000001110 false check_110000000011100 check_110000000011101

private def box_11000000001111 : RayRectangle := box_1100000000111.half true true

private theorem check_11000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001111) (main:=2) ![(1959/262144:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000111 :=
  adaptiveCornerCheck_split box_1100000000111 true check_11000000001110 check_11000000001111

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_split box_110000000011 false check_1100000000110 check_1100000000111

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def box_110000000100 : RayRectangle := box_11000000010.half false false

private def box_1100000001000 : RayRectangle := box_110000000100.half true false

private def box_11000000010000 : RayRectangle := box_1100000001000.half false false

private def pw1067 := cornerPower qLo qHi (16513493/16777216:ℚ) (9752005857464,9752005857469) (by decide +kernel)

private def pw1068 := cornerPower qLo qHi (1836587/16777216:ℚ) (300132639530,300132639540) (by decide +kernel)

private def pw1069 := cornerPower qLo qHi (263723/16777216:ℚ) (13848610139,13848610143) (by decide +kernel)

private def pw1070 := cornerPower qLo qHi (14940629/16777216:ℚ) (8321383367341,8321383367354) (by decide +kernel)

private def pt242 : CornerPoint qLo qHi := ⟨pw3,pw226,![pw1067,pw1068,pw1069,pw1070]⟩

private def pw1071 := cornerPower qLo qHi (32926565/33554432:ℚ) (9705050842100,9705050842105) (by decide +kernel)

private def pw1072 := cornerPower qLo qHi (2725019/33554432:ℚ) (186976929157,186976929165) (by decide +kernel)

private def pw1073 := cornerPower qLo qHi (890011/33554432:ℚ) (31734904974,31734904978) (by decide +kernel)

private def pw1074 := cornerPower qLo qHi (30567269/33554432:ℚ) (8626203769698,8626203769710) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw244,pw99,![pw1071,pw1072,pw1073,pw1074]⟩

private def pw1075 := cornerPower qLo qHi (8303811/8388608:ℚ) (9840256996324,9840256996328) (by decide +kernel)

private def pw1076 := cornerPower qLo qHi (871229/8388608:ℚ) (276120164087,276120164097) (by decide +kernel)

private def pw1077 := cornerPower qLo qHi (150333/8388608:ℚ) (17047005821,17047005825) (by decide +kernel)

private def pw1078 := cornerPower qLo qHi (7451843/8388608:ℚ) (8288794933060,8288794933073) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw244,pw226,![pw1075,pw1076,pw1077,pw1078]⟩

private def gap164Cap : ℚ := 4*(pw254.cert.values.hi)

private theorem gap164 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap164Cap:ℝ) :=
  momentBlendGap_rational_uniform pw254 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000010000 : Fin 3 → ℚ := ![(-7173/65536:ℚ), (249889/524288:ℚ), (-15426573/16777216:ℚ)]

private def mixed_11000000010000 : ℚ := (-1785/512:ℚ)

private def form_11000000010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000010000 mixed_11000000010000

private theorem check_11000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010000) (cross:=mixed_11000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010000) (ps:=profiles) box_11000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt242 pt243 pt244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw100,pw117,pw116] (by decide +kernel) (gx:=gap164Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap164) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11000000010001 : RayRectangle := box_1100000001000.half false true

private def pw1079 := cornerPower qLo qHi (2087479/2097152:ℚ) (9926993149553,9926993149557) (by decide +kernel)

private def pw1080 := cornerPower qLo qHi (206281/2097152:ℚ) (253321609695,253321609704) (by decide +kernel)

private def pw1081 := cornerPower qLo qHi (42441/2097152:ℚ) (20669039789,20669039793) (by decide +kernel)

private def pw1082 := cornerPower qLo qHi (1858103/2097152:ℚ) (8254564658846,8254564658860) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw144,pw226,![pw1079,pw1080,pw1081,pw1082]⟩

private def gap165Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw255.cert.values.hi

private theorem gap165 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap165Cap:ℝ) :=
  momentBlendGap_rational_separated pw255 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000010001 : Fin 3 → ℚ := ![(-659/8192:ℚ), (249877/524288:ℚ), (-15430375/16777216:ℚ)]

private def mixed_11000000010001 : ℚ := (-3567/1024:ℚ)

private def form_11000000010001 : CornerBilinear := cornerBilinearOf 2 shift_11000000010001 mixed_11000000010001

private theorem check_11000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010001) (cross:=mixed_11000000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010001) (ps:=profiles) box_11000000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt243 pt244 pt223 pt245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw100,pw117,pw116] (by decide +kernel) (gx:=gap165Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap165) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1100000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001000 :=
  adaptiveCornerCheck_split box_1100000001000 false check_11000000010000 check_11000000010001

private def box_1100000001001 : RayRectangle := box_110000000100.half true true

private theorem check_1100000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000001001) (main:=2) ![(0:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000100 :=
  adaptiveCornerCheck_split box_110000000100 true check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half false true

private theorem check_110000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000101) (main:=2) ![(1351/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010 :=
  adaptiveCornerCheck_split box_11000000010 false check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private theorem check_11000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000011) (main:=2) ![(1/256:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def box_11000000100000 : RayRectangle := box_1100000010000.half true false

private def box_110000001000000 : RayRectangle := box_11000000100000.half false false

private def pw1083 := cornerPower qLo qHi (16577427/16777216:ℚ) (9811915553901,9811915553905) (by decide +kernel)

private def pw1084 := cornerPower qLo qHi (330861/16777216:ℚ) (19839062479,19839062483) (by decide +kernel)

private def pw1085 := cornerPower qLo qHi (1248365/16777216:ℚ) (162765624535,162765624543) (by decide +kernel)

private def pw1086 := cornerPower qLo qHi (15397779/16777216:ℚ) (8728536297330,8728536297341) (by decide +kernel)

private def pt246 : CornerPoint qLo qHi := ⟨pw99,pw244,![pw1083,pw1084,pw1085,pw1086]⟩

private def pw1087 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw1088 := cornerPower qLo qHi (4153907/4194304:ℚ) (9847776597240,9847776597244) (by decide +kernel)

private def pw1089 := cornerPower qLo qHi (40397/4194304:ℚ) (6371225954,6371225957) (by decide +kernel)

private def pw1090 := cornerPower qLo qHi (368077/4194304:ℚ) (211415335261,211415335269) (by decide +kernel)

private def pw1091 := cornerPower qLo qHi (3826227/4194304:ℚ) (8645242051193,8645242051204) (by decide +kernel)

private def pt247 : CornerPoint qLo qHi := ⟨pw1087,pw3,![pw1088,pw1089,pw1090,pw1091]⟩

private def pw1092 := cornerPower qLo qHi (8347533/8388608:ℚ) (9922503190347,9922503190350) (by decide +kernel)

private def pw1093 := cornerPower qLo qHi (106611/8388608:ℚ) (9887552429,9887552433) (by decide +kernel)

private def pw1094 := cornerPower qLo qHi (696435/8388608:ℚ) (193623368344,193623368352) (by decide +kernel)

private def pw1095 := cornerPower qLo qHi (7626637/8388608:ℚ) (8599060103211,8599060103223) (by decide +kernel)

private def pt248 : CornerPoint qLo qHi := ⟨pw1087,pw244,![pw1092,pw1093,pw1094,pw1095]⟩

private def gap166Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw102.cert.values.hi

private theorem gap166 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap166Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000000 : Fin 3 → ℚ := ![(-44735/131072:ℚ), (-152371/32768:ℚ), (-7347985/8388608:ℚ)]

private def mixed_110000001000000 : ℚ := (7271/128:ℚ)

private def form_110000001000000 : CornerBilinear := cornerBilinearOf 2 shift_110000001000000 mixed_110000001000000

private theorem check_110000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000000) (cross:=mixed_110000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000000) (ps:=profiles) box_110000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt246 pt247 pt248 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap166Cap) (gy:=gap164Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap166) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap164) hp (by decide +kernel) hx hy)

private def box_110000001000001 : RayRectangle := box_11000000100000.half false true

private def box_1100000010000010 : RayRectangle := box_110000001000001.half true false

private def pw1096 := cornerPower qLo qHi (16655877/16777216:ℚ) (9885612403836,9885612403840) (by decide +kernel)

private def pw1097 := cornerPower qLo qHi (186875/16777216:ℚ) (8022336381,8022336385) (by decide +kernel)

private def pw1098 := cornerPower qLo qHi (1432059/16777216:ℚ) (202328511545,202328511554) (by decide +kernel)

private def pw1099 := cornerPower qLo qHi (15279621/16777216:ℚ) (8622613707526,8622613707538) (by decide +kernel)

private def pt249 : CornerPoint qLo qHi := ⟨pw1087,pw254,![pw1096,pw1097,pw1098,pw1099]⟩

private def pw1100 := cornerPower qLo qHi (33482857/33554432:ℚ) (9966212244788,9966212244792) (by decide +kernel)

private def pw1101 := cornerPower qLo qHi (202647/33554432:ℚ) (3040554668,3040554671) (by decide +kernel)

private def pw1102 := cornerPower qLo qHi (3217303/33554432:ℚ) (243276057220,243276057229) (by decide +kernel)

private def pw1103 := cornerPower qLo qHi (30206057/33554432:ℚ) (8465199223999,8465199224011) (by decide +kernel)

private def pt250 : CornerPoint qLo qHi := ⟨pw226,pw254,![pw1100,pw1101,pw1102,pw1103]⟩

private def pw1104 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap167Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (3/32:ℚ) pw1104.cert.values.hi

private theorem gap167 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap167Cap:ℝ) :=
  momentBlendGap_rational_separated pw1104 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap168Cap : ℚ := 4*(pw1036.cert.values.hi)

private theorem gap168 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap168Cap:ℝ) :=
  momentBlendGap_rational_uniform pw1036 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000010 : Fin 3 → ℚ := ![(50191/131072:ℚ), (31743/65536:ℚ), (-7822615/8388608:ℚ)]

private def mixed_1100000010000010 : ℚ := (-9341/1024:ℚ)

private def form_1100000010000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000010 mixed_1100000010000010

private theorem check_1100000010000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000010) (cross:=mixed_1100000010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000010) (ps:=profiles) box_1100000010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt247 pt249 pt50 pt250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw100,pw116] (by decide +kernel) (gx:=gap167Cap) (gy:=gap168Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap167) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap168) hp (by decide +kernel) hx hy)

private def box_1100000010000011 : RayRectangle := box_110000001000001.half true true

private def box_11000000100000110 : RayRectangle := box_1100000010000011.half false false

private def pw1105 := cornerPower qLo qHi (11/128:ℚ) (204512365231,204512365239) (by decide +kernel)

private def pw1106 := cornerPower qLo qHi (16700719/16777216:ℚ) (9927828858358,9927828858362) (by decide +kernel)

private def pw1107 := cornerPower qLo qHi (142033/16777216:ℚ) (5193183316,5193183320) (by decide +kernel)

private def pw1108 := cornerPower qLo qHi (1518289/16777216:ℚ) (221975420123,221975420132) (by decide +kernel)

private def pw1109 := cornerPower qLo qHi (15193391/16777216:ℚ) (8545614594574,8545614594586) (by decide +kernel)

private def pt251 : CornerPoint qLo qHi := ⟨pw1105,pw254,![pw1106,pw1107,pw1108,pw1109]⟩

private def pw1110 := cornerPower qLo qHi (16741933/16777216:ℚ) (9966688260853,9966688260856) (by decide +kernel)

private def pw1111 := cornerPower qLo qHi (166355/16777216:ℚ) (6671691212,6671691215) (by decide +kernel)

private def pw1112 := cornerPower qLo qHi (1477075/16777216:ℚ) (212501292816,212501292824) (by decide +kernel)

private def pw1113 := cornerPower qLo qHi (15169069/16777216:ℚ) (8523942373167,8523942373179) (by decide +kernel)

private def pt252 : CornerPoint qLo qHi := ⟨pw1105,pw244,![pw1110,pw1111,pw1112,pw1113]⟩

private def gap169Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (11/128:ℚ) pw1104.cert.values.hi

private theorem gap169 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((11/128:ℚ):ℝ) (gap169Cap:ℝ) :=
  momentBlendGap_rational_separated pw1104 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1114 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap170Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw1114.cert.values.hi

private theorem gap170 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap170Cap:ℝ) :=
  momentBlendGap_rational_separated pw1114 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100000110 : Fin 3 → ℚ := ![(22719/65536:ℚ), (13829/32768:ℚ), (-3899955/4194304:ℚ)]

private def mixed_11000000100000110 : ℚ := (-2025/256:ℚ)

private def form_11000000100000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000100000110 mixed_11000000100000110

private theorem check_11000000100000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100000110) (cross:=mixed_11000000100000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100000110) (ps:=profiles) box_11000000100000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt249 pt248 pt251 pt252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap169Cap) (gy:=gap170Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap169) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap170) hp (by decide +kernel) hx hy)

private def box_11000000100000111 : RayRectangle := box_1100000010000011.half false true

private theorem check_11000000100000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100000111) (main:=2) ![(20667/1048576:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000011 :=
  adaptiveCornerCheck_split box_1100000010000011 false check_11000000100000110 check_11000000100000111

private theorem check_110000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000001 :=
  adaptiveCornerCheck_split box_110000001000001 true check_1100000010000010 check_1100000010000011

private theorem check_11000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000 :=
  adaptiveCornerCheck_split box_11000000100000 false check_110000001000000 check_110000001000001

private def box_11000000100001 : RayRectangle := box_1100000010000.half true true

private def box_110000001000010 : RayRectangle := box_11000000100001.half false false

private def box_1100000010000100 : RayRectangle := box_110000001000010.half false false

private def pw1115 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw1116 := cornerPower qLo qHi (16644723/16777216:ℚ) (9875121796658,9875121796662) (by decide +kernel)

private def pw1117 := cornerPower qLo qHi (263565/16777216:ℚ) (13835462186,13835462190) (by decide +kernel)

private def pw1118 := cornerPower qLo qHi (1312141/16777216:ℚ) (176140639510,176140639518) (by decide +kernel)

private def pw1119 := cornerPower qLo qHi (15334003/16777216:ℚ) (8671305094772,8671305094784) (by decide +kernel)

private def pt253 : CornerPoint qLo qHi := ⟨pw1115,pw244,![pw1116,pw1117,pw1118,pw1119]⟩

private def pw1120 := cornerPower qLo qHi (33433639/33554432:ℚ) (9943002851803,9943002851807) (by decide +kernel)

private def pw1121 := cornerPower qLo qHi (645081/33554432:ℚ) (19054140475,19054140479) (by decide +kernel)

private def pw1122 := cornerPower qLo qHi (2480089/33554432:ℚ) (161049529686,161049529693) (by decide +kernel)

private def pw1123 := cornerPower qLo qHi (30550055/33554432:ℚ) (8618505514223,8618505514235) (by decide +kernel)

private def pt254 : CornerPoint qLo qHi := ⟨pw1115,pw144,![pw1120,pw1121,pw1122,pw1123]⟩

private def gap171Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw102.cert.values.hi

private theorem gap171 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap171Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000100 : Fin 3 → ℚ := ![(-12435/65536:ℚ), (-205271/131072:ℚ), (-14964559/16777216:ℚ)]

private def mixed_1100000010000100 : ℚ := (10675/512:ℚ)

private def form_1100000010000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000100 mixed_1100000010000100

private theorem check_1100000010000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000100) (cross:=mixed_1100000010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000100) (ps:=profiles) box_1100000010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt246 pt226 pt253 pt254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap171Cap) (gy:=gap165Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap171) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap165) hp (by decide +kernel) hx hy)

private def box_1100000010000101 : RayRectangle := box_110000001000010.half false true

private def box_11000000100001010 : RayRectangle := box_1100000010000101.half true false

private def pw1124 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw1125 := cornerPower qLo qHi (33362393/33554432:ℚ) (9909441260302,9909441260306) (by decide +kernel)

private def pw1126 := cornerPower qLo qHi (585255/33554432:ℚ) (16330308756,16330308760) (by decide +kernel)

private def pw1127 := cornerPower qLo qHi (2551335/33554432:ℚ) (168443729888,168443729896) (by decide +kernel)

private def pw1128 := cornerPower qLo qHi (30609881/33554432:ℚ) (8645271148249,8645271148261) (by decide +kernel)

private def pt255 : CornerPoint qLo qHi := ⟨pw1115,pw1124,![pw1125,pw1126,pw1127,pw1128]⟩

private def pw1129 := cornerPower qLo qHi (8366631/8388608:ℚ) (9958507990536,9958507990540) (by decide +kernel)

private def pw1130 := cornerPower qLo qHi (120281/8388608:ℚ) (11971068899,11971068903) (by decide +kernel)

private def pw1131 := cornerPower qLo qHi (677337/8388608:ℚ) (185275544508,185275544516) (by decide +kernel)

private def pw1132 := cornerPower qLo qHi (7612967/8388608:ℚ) (8574643928607,8574643928619) (by decide +kernel)

private def pt256 : CornerPoint qLo qHi := ⟨pw1087,pw1124,![pw1129,pw1130,pw1131,pw1132]⟩

private def pw1133 := cornerPower (2-qHi) (2-qLo) (128/9:ℚ) (30097105556683,30097105557538) (by decide +kernel)

private def gap172Cap : ℚ := cornerBlendUpper qHi (9/128:ℚ) (5/64:ℚ) pw1133.cert.values.hi

private theorem gap172 : MomentBlendGap criticalQ ((9/128:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap172Cap:ℝ) :=
  momentBlendGap_rational_separated pw1133 (B:=(9/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap173Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw255.cert.values.hi

private theorem gap173 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap173Cap:ℝ) :=
  momentBlendGap_rational_separated pw255 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100001010 : Fin 3 → ℚ := ![(9319/32768:ℚ), (11797/32768:ℚ), (-3880543/4194304:ℚ)]

private def mixed_11000000100001010 : ℚ := (-3445/512:ℚ)

private def form_11000000100001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000100001010 mixed_11000000100001010

private theorem check_11000000100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100001010) (cross:=mixed_11000000100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100001010) (ps:=profiles) box_11000000100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt253 pt255 pt248 pt256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap172Cap) (gy:=gap173Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap172) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap173) hp (by decide +kernel) hx hy)

private def box_11000000100001011 : RayRectangle := box_1100000010000101.half true true

private def pw1134 := cornerPower qLo qHi (33541045/33554432:ℚ) (9993677313041,9993677313044) (by decide +kernel)

private def pw1135 := cornerPower qLo qHi (537675/33554432:ℚ) (14276695408,14276695412) (by decide +kernel)

private def pw1136 := cornerPower qLo qHi (2634827/33554432:ℚ) (177263755135,177263755143) (by decide +kernel)

private def pw1137 := cornerPower qLo qHi (30395317/33554432:ℚ) (8549419262738,8549419262750) (by decide +kernel)

private def pt257 : CornerPoint qLo qHi := ⟨pw1087,pw144,![pw1134,pw1135,pw1136,pw1137]⟩

private def pw1138 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap174Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw1138.cert.values.hi

private theorem gap174 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap174Cap:ℝ) :=
  momentBlendGap_rational_separated pw1138 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100001011 : Fin 3 → ℚ := ![(18383/65536:ℚ), (23765/65536:ℚ), (-15522685/16777216:ℚ)]

private def mixed_11000000100001011 : ℚ := (-3275/512:ℚ)

private def form_11000000100001011 : CornerBilinear := cornerBilinearOf 2 shift_11000000100001011 mixed_11000000100001011

private theorem check_11000000100001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100001011) (cross:=mixed_11000000100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100001011) (ps:=profiles) box_11000000100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt255 pt254 pt256 pt257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap172Cap) (gy:=gap174Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap172) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap174) hp (by decide +kernel) hx hy)

private theorem check_1100000010000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000101 :=
  adaptiveCornerCheck_split box_1100000010000101 true check_11000000100001010 check_11000000100001011

private theorem check_110000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000010 :=
  adaptiveCornerCheck_split box_110000001000010 false check_1100000010000100 check_1100000010000101

private def box_110000001000011 : RayRectangle := box_11000000100001.half false true

private def box_1100000010000110 : RayRectangle := box_110000001000011.half false false

private def box_11000000100001100 : RayRectangle := box_1100000010000110.half true false

private def box_110000001000011000 : RayRectangle := box_11000000100001100.half false false

private def pw1139 := cornerPower qLo qHi (21/256:ℚ) (189975660062,189975660070) (by decide +kernel)

private def pw1140 := cornerPower qLo qHi (33437911/33554432:ℚ) (9945016577818,9945016577821) (by decide +kernel)

private def pw1141 := cornerPower qLo qHi (378665/33554432:ℚ) (8190188327,8190188330) (by decide +kernel)

private def pw1142 := cornerPower qLo qHi (2869033/33554432:ℚ) (202879099323,202879099331) (by decide +kernel)

private def pw1143 := cornerPower qLo qHi (30423255/33554432:ℚ) (8561877625315,8561877625327) (by decide +kernel)

private def pt258 : CornerPoint qLo qHi := ⟨pw1139,pw244,![pw1140,pw1141,pw1142,pw1143]⟩

private def pw1144 := cornerPower qLo qHi (4189519/4194304:ℚ) (9981924260660,9981924260663) (by decide +kernel)

private def pw1145 := cornerPower qLo qHi (53937/4194304:ℚ) (10073850730,10073850733) (by decide +kernel)

private def pw1146 := cornerPower qLo qHi (348849/4194304:ℚ) (194180207497,194180207505) (by decide +kernel)

private def pw1147 := cornerPower qLo qHi (3796303/4194304:ℚ) (8538324395341,8538324395353) (by decide +kernel)

private def pt259 : CornerPoint qLo qHi := ⟨pw1139,pw1124,![pw1144,pw1145,pw1146,pw1147]⟩

private def gap175Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (21/256:ℚ) pw1104.cert.values.hi

private theorem gap175 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((21/256:ℚ):ℝ) (gap175Cap:ℝ) :=
  momentBlendGap_rational_separated pw1104 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000011000 : Fin 3 → ℚ := ![(21455/65536:ℚ), (6531/16384:ℚ), (-973657/1048576:ℚ)]

private def mixed_110000001000011000 : ℚ := (-1849/256:ℚ)

private def form_110000001000011000 : CornerBilinear := cornerBilinearOf 2 shift_110000001000011000 mixed_110000001000011000

private theorem check_110000001000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000011000) (cross:=mixed_110000001000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000011000) (ps:=profiles) box_110000001000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt248 pt256 pt258 pt259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap175Cap) (gy:=gap173Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap175) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap173) hp (by decide +kernel) hx hy)

private def box_110000001000011001 : RayRectangle := box_11000000100001100.half false true

private theorem check_110000001000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001000011001) (main:=2) ![(19185/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(21531/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000100001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001100 :=
  adaptiveCornerCheck_split box_11000000100001100 false check_110000001000011000 check_110000001000011001

private def box_11000000100001101 : RayRectangle := box_1100000010000110.half true true

private theorem check_11000000100001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100001101) (main:=2) ![(1109/65536:ℚ), (213/262144:ℚ), (1:ℚ)] ![(21531/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000110 :=
  adaptiveCornerCheck_split box_1100000010000110 true check_11000000100001100 check_11000000100001101

private def box_1100000010000111 : RayRectangle := box_110000001000011.half false true

private theorem check_1100000010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000010000111) (main:=2) ![(20667/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000011 :=
  adaptiveCornerCheck_split box_110000001000011 false check_1100000010000110 check_1100000010000111

private theorem check_11000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001 :=
  adaptiveCornerCheck_split box_11000000100001 false check_110000001000010 check_110000001000011

private theorem check_1100000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000 :=
  adaptiveCornerCheck_split box_1100000010000 true check_11000000100000 check_11000000100001

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private theorem check_1100000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010001) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9151649036351,9151649036368),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def box_1100000010010 : RayRectangle := box_110000001001.half false false

private def box_11000000100100 : RayRectangle := box_1100000010010.half false false

private def box_110000001001000 : RayRectangle := box_11000000100100.half true false

private def box_1100000010010000 : RayRectangle := box_110000001001000.half false false

private def box_11000000100100000 : RayRectangle := box_1100000010010000.half true false

private def pw1148 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw1149 := cornerPower qLo qHi (33387121/33554432:ℚ) (9921085042847,9921085042851) (by decide +kernel)

private def pw1150 := cornerPower qLo qHi (822671/33554432:ℚ) (28014335383,28014335387) (by decide +kernel)

private def pw1151 := cornerPower qLo qHi (2264463/33554432:ℚ) (139428069197,139428069204) (by decide +kernel)

private def pw1152 := cornerPower qLo qHi (30634609/33554432:ℚ) (8656343185861,8656343185873) (by decide +kernel)

private def pt260 : CornerPoint qLo qHi := ⟨pw99,pw1148,![pw1149,pw1150,pw1151,pw1152]⟩

private def pw1153 := cornerPower qLo qHi (16751633/16777216:ℚ) (9975842232937,9975842232940) (by decide +kernel)

private def pw1154 := cornerPower qLo qHi (353263/16777216:ℚ) (22009866539,22009866543) (by decide +kernel)

private def pw1155 := cornerPower qLo qHi (1205231/16777216:ℚ) (153942404782,153942404790) (by decide +kernel)

private def pw1156 := cornerPower qLo qHi (15244305/16777216:ℚ) (8591047452236,8591047452248) (by decide +kernel)

private def pt261 : CornerPoint qLo qHi := ⟨pw1115,pw1148,![pw1153,pw1154,pw1155,pw1156]⟩

private def gap176Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw245.cert.values.hi

private theorem gap176 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap176Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100100000 : Fin 3 → ℚ := ![(14721/65536:ℚ), (5509/16384:ℚ), (-15463245/16777216:ℚ)]

private def mixed_11000000100100000 : ℚ := (-2903/512:ℚ)

private def form_11000000100100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000100100000 mixed_11000000100100000

private theorem check_11000000100100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100100000) (cross:=mixed_11000000100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100100000) (ps:=profiles) box_11000000100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt226 pt260 pt254 pt261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap171Cap) (gy:=gap176Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap171) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap176) hp (by decide +kernel) hx hy)

private def box_11000000100100001 : RayRectangle := box_1100000010010000.half true true

private def box_110000001001000010 : RayRectangle := box_11000000100100001.half false false

private def pw1157 := cornerPower qLo qHi (17/256:ℚ) (135908106450,135908106457) (by decide +kernel)

private def pw1158 := cornerPower qLo qHi (16722937/16777216:ℚ) (9948770561052,9948770561056) (by decide +kernel)

private def pw1159 := cornerPower qLo qHi (381959/16777216:ℚ) (24910194017,24910194021) (by decide +kernel)

private def pw1160 := cornerPower qLo qHi (1168391/16777216:ℚ) (146551294272,146551294279) (by decide +kernel)

private def pw1161 := cornerPower qLo qHi (15281145/16777216:ℚ) (8623976855417,8623976855428) (by decide +kernel)

private def pt262 : CornerPoint qLo qHi := ⟨pw1157,pw1148,![pw1158,pw1159,pw1160,pw1161]⟩

private def pw1162 := cornerPower qLo qHi (4189067/4194304:ℚ) (9980217416669,9980217416672) (by decide +kernel)

private def pw1163 := cornerPower qLo qHi (103541/4194304:ℚ) (28320271718,28320271722) (by decide +kernel)

private def pw1164 := cornerPower qLo qHi (283765/4194304:ℚ) (139980537357,139980537364) (by decide +kernel)

private def pw1165 := cornerPower qLo qHi (3812235/4194304:ℚ) (8595187885950,8595187885962) (by decide +kernel)

private def pt263 : CornerPoint qLo qHi := ⟨pw1157,pw1006,![pw1162,pw1163,pw1164,pw1165]⟩

private def gap177Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (17/256:ℚ) pw102.cert.values.hi

private theorem gap177 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((17/256:ℚ):ℝ) (gap177Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1166 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap178Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw1166.cert.values.hi

private theorem gap178 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap178Cap:ℝ) :=
  momentBlendGap_rational_separated pw1166 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001001000010 : Fin 3 → ℚ := ![(13653/65536:ℚ), (2779/8192:ℚ), (-15453337/16777216:ℚ)]

private def mixed_110000001001000010 : ℚ := (-687/128:ℚ)

private def form_110000001001000010 : CornerBilinear := cornerBilinearOf 2 shift_110000001001000010 mixed_110000001001000010

private theorem check_110000001001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001000010) (cross:=mixed_110000001001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001000010) (ps:=profiles) box_110000001001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt260 pt230 pt262 pt263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw117,pw243,pw116] (by decide +kernel) (gx:=gap177Cap) (gy:=gap178Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap177) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap178) hp (by decide +kernel) hx hy)

private def box_110000001001000011 : RayRectangle := box_11000000100100001.half false true

private theorem check_110000001001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001001000011) (main:=2) ![(13681/1048576:ℚ), (965/524288:ℚ), (1:ℚ)] ![(7835/524288:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000100100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100001 :=
  adaptiveCornerCheck_split box_11000000100100001 false check_110000001001000010 check_110000001001000011

private theorem check_1100000010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010000 :=
  adaptiveCornerCheck_split box_1100000010010000 true check_11000000100100000 check_11000000100100001

private def box_1100000010010001 : RayRectangle := box_110000001001000.half false true

private theorem check_1100000010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010010001) (main:=2) ![⟨(162108753883,162108753890),
    (2116202734453,2116202734516),
    (2250731490695,2250731490759)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9392736706477,9392736706490),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000 :=
  adaptiveCornerCheck_split box_110000001001000 false check_1100000010010000 check_1100000010010001

private def box_110000001001001 : RayRectangle := box_11000000100100.half true true

private theorem check_110000001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001001001) (main:=2) ![(97/8192:ℚ), (323/131072:ℚ), (1:ℚ)] ![(18515/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100 :=
  adaptiveCornerCheck_split box_11000000100100 true check_110000001001000 check_110000001001001

private def box_11000000100101 : RayRectangle := box_1100000010010.half false true

private theorem check_11000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100101) (main:=2) ![(1109/65536:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010 :=
  adaptiveCornerCheck_split box_1100000010010 false check_11000000100100 check_11000000100101

private def box_1100000010011 : RayRectangle := box_110000001001.half false true

private theorem check_1100000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000010011) (main:=2) ![(11877/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_split box_110000001001 false check_1100000010010 check_1100000010011

private theorem check_11000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private theorem check_11000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000101) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000011) (main:=2) ![(97/8192:ℚ), (97/8192:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000001) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private theorem check_11000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_omitted (r:=box_11000010) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private theorem check_11000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000011) (main:=2) ![(4705/131072:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110001) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11001) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1101) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/40:ℚ), (11/40:ℚ), (9/20:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (1089/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(25/99:ℚ), (25/99:ℚ), (49/99:ℚ), (0:ℚ)], ![(1/4:ℚ), (1/4:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ)], ![(459557793/1048576000:ℚ), (2354357963/8388608000:ℚ), (2357787693/8388608000:ℚ)], ![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(919343181/2097152000:ℚ), (306886899/838860800:ℚ), (821183143/4194304000:ℚ)], ![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ)], ![(25310971/52428800:ℚ), (108385573/419430400:ℚ), (108557059/419430400:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(809971751/1677721600:ℚ), (122776771/335544320:ℚ), (126932997/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaLowerHigh3QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/40:ℚ), (11/40:ℚ), (9/20:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (1089/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(25/99:ℚ), (25/99:ℚ), (49/99:ℚ), (0:ℚ)], ![(1/4:ℚ), (1/4:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ)], ![(459557793/1048576000:ℚ), (2354357963/8388608000:ℚ), (2357787693/8388608000:ℚ)], ![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(919343181/2097152000:ℚ), (306886899/838860800:ℚ), (821183143/4194304000:ℚ)], ![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ)], ![(25310971/52428800:ℚ), (108385573/419430400:ℚ), (108557059/419430400:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(809971751/1677721600:ℚ), (122776771/335544320:ℚ), (126932997/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh3QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

