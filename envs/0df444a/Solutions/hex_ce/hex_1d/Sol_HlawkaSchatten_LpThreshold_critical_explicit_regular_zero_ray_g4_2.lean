-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:02:18.552516+00:00
-- url     : https://prove2.me/submissions/79822cff-661c-4e8b-b3fc-841ba63ad723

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

namespace HlawkaExplicitZeroBox101Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)],![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)]⟩,
  ⟨![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)],![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)]⟩,
  ⟨![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)],![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)],![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)]⟩,
  ⟨![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)]⟩,
  ⟨![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)]⟩,
  ⟨![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]⟩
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

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (11273445/16777216:ℚ) (5325191505039,5325191505065) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (22280987/16777216:ℚ) (15677990916693,15677990916743) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5920523/16777216:ℚ) (1918786451120,1918786451144) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (14309131/16777216:ℚ) (7770850842006,7770850842022) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (19245301/16777216:ℚ) (12430007533904,12430007533925) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (4107667/8388608:ℚ) (3224865263943,3224865263971) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (8475245/8388608:ℚ) (10164187671015,10164187671019) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8301971/8388608:ℚ) (9836801283445,9836801283449) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (760671/4194304:ℚ) (668049860610,668049860626) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2857823/4194304:ℚ) (5443851791168,5443851791193) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3433633/4194304:ℚ) (7282109427791,7282109427810) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(1496737/4194304:ℚ), (3561075/8388608:ℚ), (-399037/2097152:ℚ)]

private def mixed_0000 : ℚ := (11267/131072:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw19 := cornerPower qLo qHi (6992791/33554432:ℚ) (832689486983,832689487000) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (32158615/33554432:ℚ) (9348746678629,9348746678636) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (34950249/33554432:ℚ) (10667298368517,10667298368524) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (1024989/16777216:ℚ) (119084278148,119084278155) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (13607901/16777216:ℚ) (7175981877579,7175981877598) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (11557923/16777216:ℚ) (5539741653180,5539741653205) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9413597/16777216:ℚ) (4001575405733,4001575405761) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00010 : Fin 3 → ℚ := ![(1064665/2097152:ℚ), (333183/524288:ℚ), (971779/4194304:ℚ)]

private def mixed_00010 : ℚ := (812865/2097152:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 1 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half true false

private def box_0001100 : RayRectangle := box_000110.half false false

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001100) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101 : RayRectangle := box_000110.half false true

private def pw31 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4439245/33554432:ℚ) (405232537184,405232537195) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (29605069/33554432:ℚ) (8199808203540,8199808203554) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (29115187/33554432:ℚ) (7985797130407,7985797130422) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (12827853/33554432:ℚ) (2178342330527,2178342330552) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw31,pw13,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (2391641/33554432:ℚ) (152041651930,152041651937) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (31751769/33554432:ℚ) (9161983058147,9161983058155) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (26968487/33554432:ℚ) (7072902362188,7072902362208) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (10780249/33554432:ℚ) (1653566058042,1653566058065) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw31,pw26,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (408365/33554432:ℚ) (9231454091,9231454094) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29768493/33554432:ℚ) (8271665774003,8271665774017) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (20563155/33554432:ℚ) (4601947383004,4601947383031) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (17185581/33554432:ℚ) (3462841437849,3462841437876) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw40,pw41,pw42,pw43]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_0001101 : Fin 3 → ℚ := ![(2617019/4194304:ℚ), (6194699/8388608:ℚ), (1267521/2097152:ℚ)]

private def mixed_0001101 : ℚ := (405991/524288:ℚ)

private def form_0001101 : CornerBilinear := cornerBilinearOf 1 shift_0001101 mixed_0001101

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001101) (cross:=mixed_0001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001101) (ps:=profiles) box_0001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt5 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw29,pw16,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 false check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_omitted (r:=box_0001110) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001111 : RayRectangle := box_000111.half false true

private def box_00011110 : RayRectangle := box_0001111.half true false

private def pw48 := cornerPower qLo qHi (742627/16777216:ℚ) (71456436120,71456436126) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (16471267/16777216:ℚ) (9712512059551,9712512059556) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (12888861/16777216:ℚ) (6584356011107,6584356011128) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (4936931/16777216:ℚ) (1438693637400,1438693637422) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (641/8388608:ℚ) (2985215,2985218) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (7863679/8388608:ℚ) (9026500635125,9026500635134) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (4719233/8388608:ℚ) (4018343667168,4018343667195) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4193663/8388608:ℚ) (3332525956191,3332525956219) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw57.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_00011110 : Fin 3 → ℚ := ![(400243/524288:ℚ), (14379003/16777216:ℚ), (1628563/1048576:ℚ)]

private def mixed_00011110 : ℚ := (247729/131072:ℚ)

private def form_00011110 : CornerBilinear := cornerBilinearOf 1 shift_00011110 mixed_00011110

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110) (cross:=mixed_00011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110) (ps:=profiles) box_00011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw18,pw59,pw60] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00011111 : RayRectangle := box_0001111.half true true

private def box_000111110 : RayRectangle := box_00011111.half false false

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_omitted (r:=box_000111110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000111111 : RayRectangle := box_00011111.half false true

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_omitted (r:=box_000111111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_split box_00011111 false check_000111110 check_000111111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 true check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 false check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw61 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (5397111/16777216:ℚ) (1656964391488,1656964391511) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (11380105/16777216:ℚ) (5405266646430,5405266646455) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (22174327/16777216:ℚ) (15559204259801,15559204259850) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw62,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1088513/33554432:ℚ) (43664002482,43664002487) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (17865729/33554432:ℚ) (3682557719203,3682557719231) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15688703/33554432:ℚ) (2997120909203,2997120909230) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (34642945/33554432:ℚ) (10519022080809,10519022080816) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw61,pw3,![pw65,pw66,pw67,pw68]⟩

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(251959/524288:ℚ), (2040005/4194304:ℚ), (-1317101/8388608:ℚ)]

private def mixed_0010 : ℚ := (639591/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw15,pw69,pw17] (by decide +kernel) (gx:=gap5Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw70 := cornerPower qLo qHi (3472205/33554432:ℚ) (274525604588,274525604598) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (20249421/33554432:ℚ) (4491161095895,4491161095922) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (21693619/33554432:ℚ) (5009331333369,5009331333395) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (28638029/33554432:ℚ) (7779359729681,7779359729697) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (19825/16777216:ℚ) (229092914,229092917) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (12602737/16777216:ℚ) (6354193684372,6354193684394) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (8368783/16777216:ℚ) (3320856032852,3320856032879) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw74,pw75,pw76,pw75]⟩

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(2786811/4194304:ℚ), (5988409/8388608:ℚ), (170573/524288:ℚ)]

private def mixed_001100 : ℚ := (602835/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt5 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw59,pw78,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw79 := cornerPower qLo qHi (1118783/33554432:ℚ) (45604111022,45604111027) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (28241345/33554432:ℚ) (7609262221687,7609262221704) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (13701695/33554432:ℚ) (2418178007549,2418178007575) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (24047041/33554432:ℚ) (5897589672435,5897589672459) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_0011010 : Fin 3 → ℚ := ![(6153/8192:ℚ), (420501/524288:ℚ), (1421899/2097152:ℚ)]

private def mixed_0011010 : ℚ := (120795/131072:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 1 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw83,pw84,pw85] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half true true

private def box_00110110 : RayRectangle := box_0011011.half false false

private def pw86 := cornerPower qLo qHi (234225/16777216:ℚ) (11475119761,11475119764) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16542991/16777216:ℚ) (9779630289341,9779630289345) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (8622833/16777216:ℚ) (3482050099466,3482050099494) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (8154383/16777216:ℚ) (3187026078853,3187026078881) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw61,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (44265/8388608:ℚ) (2454950614,2454950617) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (7295767/8388608:ℚ) (8015327022890,8015327022905) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (4238569/8388608:ℚ) (3389262048391,3389262048419) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (5198615/8388608:ℚ) (4684262609890,4684262609917) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw90,pw26,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (406243/8388608:ℚ) (82399856005,82399856011) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (7982365/8388608:ℚ) (9243381427464,9243381427472) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3551971/8388608:ℚ) (2561294521294,2561294521320) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4836637/8388608:ℚ) (4177937257894,4177937257922) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw90,pw61,![pw95,pw96,pw97,pw98]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw28.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_00110110 : Fin 3 → ℚ := ![(470315/1048576:ℚ), (5841339/8388608:ℚ), (-1064051/2097152:ℚ)]

private def mixed_00110110 : ℚ := (-571097/262144:ℚ)

private def form_00110110 : CornerBilinear := cornerBilinearOf 1 shift_00110110 mixed_00110110

private theorem check_00110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110110) (cross:=mixed_00110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110110) (ps:=profiles) box_00110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw99,pw99] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00110111 : RayRectangle := box_0011011.half false true

private def pw100 := cornerPower qLo qHi (3156755/33554432:ℚ) (236059620848,236059620857) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (30397677/33554432:ℚ) (8550471396108,8550471396120) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (11545363/33554432:ℚ) (1843401049717,1843401049741) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (22009069/33554432:ℚ) (5125272251360,5125272251386) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw61,![pw100,pw101,pw102,pw103]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110111 : Fin 3 → ℚ := ![(565369/2097152:ℚ), (10556895/16777216:ℚ), (-280235/524288:ℚ)]

private def mixed_00110111 : ℚ := (-147515/65536:ℚ)

private def form_00110111 : CornerBilinear := cornerBilinearOf 1 shift_00110111 mixed_00110111

private theorem check_00110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110111) (cross:=mixed_00110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110111) (ps:=profiles) box_00110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt15 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw29,pw60,pw84] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 false check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw104 := cornerPower qLo qHi (6645663/33554432:ℚ) (768132287040,768132287057) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (26908769/33554432:ℚ) (7048094812242,7048094812261) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw104,pw105,pw104,pw105]⟩

private def gap9Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00111 : Fin 3 → ℚ := ![(176349/1048576:ℚ), (10131553/16777216:ℚ), (20451/262144:ℚ)]

private def mixed_00111 : ℚ := (-17269/32768:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 1 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt19 pt12 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw83,pw107,pw108] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half true false

private def box_0100000 : RayRectangle := box_010000.half false false

private theorem check_0100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_omitted (r:=box_0100000) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100001 : RayRectangle := box_010000.half false true

private theorem check_0100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_omitted (r:=box_0100001) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 false check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half true true

private theorem check_010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_omitted (r:=box_010001) (main:=1) ![⟨(6338358327432,6338358327455),
    (10000000000000,10000000000000),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 true check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_omitted (r:=box_01001) (main:=1) ![⟨(6338358327432,6338358327455),
    (10000000000000,10000000000000),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def pw109 := cornerPower qLo qHi (958631/4194304:ℚ) (963885987860,963885987878) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (5332825/4194304:ℚ) (14632128678165,14632128678205) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3055783/4194304:ℚ) (6053525662987,6053525663010) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw109,pw110,pw111,pw109]⟩

private def pw112 := cornerPower qLo qHi (18512935/33554432:ℚ) (3896228509695,3896228509722) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (48595929/33554432:ℚ) (17986274365233,17986274365307) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw112,pw113,pw112,pw112]⟩

private def pw114 := cornerPower qLo qHi (13884701/33554432:ℚ) (2469569171524,2469569171550) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (36446947/33554432:ℚ) (11400345314214,11400345314227) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (2892515/33554432:ℚ) (205517210317,205517210325) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw114,pw115,pw114,pw116]⟩

private def pw117 := cornerPower qLo qHi (26047371/33554432:ℚ) (6693855316891,6693855316912) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (41061493/33554432:ℚ) (13771371394252,13771371394285) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (9270155/33554432:ℚ) (1301787987036,1301787987056) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw117,pw118,pw119,pw119]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(1745869/4194304:ℚ), (10158315/16777216:ℚ), (-5092845/8388608:ℚ)]

private def mixed_0101 : ℚ := (-1318783/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw120,pw121,pw47] (by decide +kernel) (gx:=gap0Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def box_011000000 : RayRectangle := box_01100000.half false false

private def box_0110000000 : RayRectangle := box_011000000.half true false

private def box_01100000000 : RayRectangle := box_0110000000.half false false

private def box_011000000000 : RayRectangle := box_01100000000.half true false

private def box_0110000000000 : RayRectangle := box_011000000000.half true false

private def pw122 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (554553/33554432:ℚ) (14993498718,14993498722) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (33262023/33554432:ℚ) (9862231432534,9862231432538) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (17069625/33554432:ℚ) (3425882294769,3425882294797) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16222663/33554432:ℚ) (3160398593393,3160398593420) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw122,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (29759/1048576:ℚ) (35325816329,35325816334) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1018817/1048576:ℚ) (9553930031380,9553930031386) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (488511/1048576:ℚ) (2980076532265,2980076532292) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (560065/1048576:ℚ) (3700984510988,3700984511016) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw127,pw61,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (1057101/33554432:ℚ) (41683805289,41683805293) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32759475/33554432:ℚ) (9627108166113,9627108166118) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (15475021/33554432:ℚ) (2932679156922,2932679156949) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (17817267/33554432:ℚ) (3666737797834,3666737797861) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw127,pw122,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw136.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw137.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw137 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000000000 : Fin 3 → ℚ := ![(282369/524288:ℚ), (6219031/8388608:ℚ), (-104711/131072:ℚ)]

private def mixed_0110000000000 : ℚ := (-9355/4096:ℚ)

private def form_0110000000000 : CornerBilinear := cornerBilinearOf 1 shift_0110000000000 mixed_0110000000000

private theorem check_0110000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000000000) (cross:=mixed_0110000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000000000) (ps:=profiles) box_0110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw60,pw47] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0110000000001 : RayRectangle := box_011000000000.half true true

private theorem check_0110000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000000001 :=
  adaptiveCornerCheck_omitted (r:=box_0110000000001) (main:=1) ![⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(3542053937823,3542053937850),
    (7083989352498,7083989352546),
    (6543997301413,6543997301466)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000000 :=
  adaptiveCornerCheck_split box_011000000000 true check_0110000000000 check_0110000000001

private def box_011000000001 : RayRectangle := box_01100000000.half true true

private theorem check_011000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000001 :=
  adaptiveCornerCheck_omitted (r:=box_011000000001) (main:=1) ![⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(3416259908262,3416259908290),
    (7025453282430,7025453282478),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000000 :=
  adaptiveCornerCheck_split box_01100000000 true check_011000000000 check_011000000001

private def box_01100000001 : RayRectangle := box_0110000000.half false true

private def pw138 := cornerPower qLo qHi (346871/8388608:ℚ) (64146011386,64146011391) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (8303881/8388608:ℚ) (9840388472507,9840388472511) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3754743/8388608:ℚ) (2796882633266,2796882633293) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4371721/8388608:ℚ) (3559559327000,3559559327027) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw127,pw56,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (1008319/16777216:ℚ) (116029256171,116029256177) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16293185/16777216:ℚ) (9546604565386,9546604565391) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (6775487/16777216:ℚ) (2376153265086,2376153265112) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (9477441/16777216:ℚ) (4044675111835,4044675111863) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw90,pw56,![pw142,pw143,pw144,pw145]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw28.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap14Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_01100000001 : Fin 3 → ℚ := ![(93973/262144:ℚ), (2779035/4194304:ℚ), (196901/262144:ℚ)]

private def mixed_01100000001 : ℚ := (21765/16384:ℚ)

private def form_01100000001 : CornerBilinear := cornerBilinearOf 1 shift_01100000001 mixed_01100000001

private theorem check_01100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000001) (cross:=mixed_01100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000001) (ps:=profiles) box_01100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt18 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw147,pw148] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0110000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000000 :=
  adaptiveCornerCheck_split box_0110000000 false check_01100000000 check_01100000001

private def box_0110000001 : RayRectangle := box_011000000.half true true

private def box_01100000010 : RayRectangle := box_0110000001.half false false

private theorem check_01100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000010 :=
  adaptiveCornerCheck_omitted (r:=box_01100000010) (main:=1) ![⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100000011 : RayRectangle := box_0110000001.half false true

private def box_011000000110 : RayRectangle := box_01100000011.half false false

private def box_0110000001100 : RayRectangle := box_011000000110.half true false

private def pw149 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (809799/16777216:ℚ) (81968360033,81968360039) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16753849/16777216:ℚ) (9977933926080,9977933926083) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (7363399/16777216:ℚ) (2711137448927,2711137448954) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (8627385/16777216:ℚ) (3484963990658,3484963990686) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw127,pw149,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1693217/33554432:ℚ) (87951765711,87951765717) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (32909791/33554432:ℚ) (9697215782591,9697215782596) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (14276129/33554432:ℚ) (2580821238968,2580821238995) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (18229727/33554432:ℚ) (3802182156358,3802182156386) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw154,pw56,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (1937483/33554432:ℚ) (108894247354,108894247360) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33189813/33554432:ℚ) (9828318375807,9828318375811) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (13996107/33554432:ℚ) (2501048764231,2501048764257) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (17985461/33554432:ℚ) (3721750647125,3721750647153) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw154,pw149,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw163.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw164.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000001100 : Fin 3 → ℚ := ![(242859/524288:ℚ), (5956977/8388608:ℚ), (-70049/131072:ℚ)]

private def mixed_0110000001100 : ℚ := (-1519/1024:ℚ)

private def form_0110000001100 : CornerBilinear := cornerBilinearOf 1 shift_0110000001100 mixed_0110000001100

private theorem check_0110000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000001100) (cross:=mixed_0110000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000001100) (ps:=profiles) box_0110000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw147,pw47] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0110000001101 : RayRectangle := box_011000000110.half true true

private theorem check_0110000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000001101 :=
  adaptiveCornerCheck_omitted (r:=box_0110000001101) (main:=1) ![⟨(2546421912146,2546421912172),
    (6165745954114,6165745954171),
    (5904169184603,5904169184663)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(3584357364111,3584357364138),
    (7025453282430,7025453282478),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000110 :=
  adaptiveCornerCheck_split box_011000000110 true check_0110000001100 check_0110000001101

private def box_011000000111 : RayRectangle := box_01100000011.half false true

private def pw165 := cornerPower qLo qHi (1094627/16777216:ℚ) (132160074929,132160074936) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (16731165/16777216:ℚ) (9956530041178,9956530041181) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (6861795/16777216:ℚ) (2424305471994,2424305472020) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (8866845/16777216:ℚ) (3639514050703,3639514050731) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw154,pw44,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (1267075/16777216:ℚ) (166649001805,166649001812) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (16558717/16777216:ℚ) (9794369233842,9794369233846) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (6509955/16777216:ℚ) (2230259978313,2230259978338) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (9218685/16777216:ℚ) (3871052334992,3871052335020) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw90,pw44,![pw169,pw170,pw171,pw172]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-13/32:ℚ) (-3/8:ℚ) pw28.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-13/32:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw164.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000000111 : Fin 3 → ℚ := ![(111171/262144:ℚ), (5827369/8388608:ℚ), (-62731/131072:ℚ)]

private def mixed_011000000111 : ℚ := (-21475/16384:ℚ)

private def form_011000000111 : CornerBilinear := cornerBilinearOf 1 shift_011000000111 mixed_011000000111

private theorem check_011000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000000111) (cross:=mixed_011000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000000111) (ps:=profiles) box_011000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw18,pw136,pw148] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_01100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000011 :=
  adaptiveCornerCheck_split box_01100000011 false check_011000000110 check_011000000111

private theorem check_0110000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000001 :=
  adaptiveCornerCheck_split box_0110000001 false check_01100000010 check_01100000011

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_split box_011000000 true check_0110000000 check_0110000001

private def box_011000001 : RayRectangle := box_01100000.half false true

private def box_0110000010 : RayRectangle := box_011000001.half true false

private def pw173 := cornerPower qLo qHi (932371/8388608:ℚ) (307457765101,307457765111) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (7718381/8388608:ℚ) (8763587178941,8763587178952) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2767379/8388608:ℚ) (1724441097323,1724441097346) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (5359085/8388608:ℚ) (4915497486564,4915497486591) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw56,![pw173,pw174,pw175,pw176]⟩

private def shift_0110000010 : Fin 3 → ℚ := ![(565369/2097152:ℚ), (10556895/16777216:ℚ), (-410567/524288:ℚ)]

private def mixed_0110000010 : ℚ := (-181063/65536:ℚ)

private def form_0110000010 : CornerBilinear := cornerBilinearOf 1 shift_0110000010 mixed_0110000010

private theorem check_0110000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000010) (cross:=mixed_0110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000010) (ps:=profiles) box_0110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt29 pt19 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw136,pw107] (by decide +kernel) (gx:=gap8Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0110000011 : RayRectangle := box_011000001.half true true

private def pw177 := cornerPower qLo qHi (1080309/8388608:ℚ) (388292014031,388292014043) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (7832587/8388608:ℚ) (8969999328460,8969999328469) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (2653173/8388608:ℚ) (1613016024180,1613016024202) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (5211147/8388608:ℚ) (4702172748785,4702172748811) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw44,![pw177,pw178,pw179,pw180]⟩

private def shift_0110000011 : Fin 3 → ℚ := ![(229273/1048576:ℚ), (323821/524288:ℚ), (-26993/65536:ℚ)]

private def mixed_0110000011 : ℚ := (-145/128:ℚ)

private def form_0110000011 : CornerBilinear := cornerBilinearOf 1 shift_0110000011 mixed_0110000011

private theorem check_0110000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000011) (cross:=mixed_0110000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000011) (ps:=profiles) box_0110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw163,pw107] (by decide +kernel) (gx:=gap8Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_split box_011000001 true check_0110000010 check_0110000011

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 false check_011000000 check_011000001

private def box_01100001 : RayRectangle := box_0110000.half true true

private def box_011000010 : RayRectangle := box_01100001.half false false

private def box_0110000100 : RayRectangle := box_011000010.half false false

private theorem check_0110000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000100 :=
  adaptiveCornerCheck_omitted (r:=box_0110000100) (main:=1) ![⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000101 : RayRectangle := box_011000010.half false true

private def box_01100001010 : RayRectangle := box_0110000101.half true false

private def box_011000010100 : RayRectangle := box_01100001010.half false false

private theorem check_011000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000010100 :=
  adaptiveCornerCheck_omitted (r:=box_011000010100) (main:=1) ![⟨(2546421912146,2546421912172),
    (6165745954114,6165745954171),
    (5904169184603,5904169184663)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(3333333333331,3333333333358),
    (6907329645557,6907329645606),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000010101 : RayRectangle := box_01100001010.half false true

private def box_0110000101010 : RayRectangle := box_011000010101.half true false

private def box_01100001010100 : RayRectangle := box_0110000101010.half false false

private theorem check_01100001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001010100 :=
  adaptiveCornerCheck_omitted (r:=box_01100001010100) (main:=1) ![⟨(2325872551396,2325872551422),
    (5904169184603,5904169184663),
    (5770253977045,5770253977105)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(3669518874201,3669518874229),
    (7025453282430,7025453282478),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100001010101 : RayRectangle := box_0110000101010.half false true

private def box_011000010101010 : RayRectangle := box_01100001010101.half true false

private def pw181 := cornerPower qLo qHi (25/64:ℚ) (2254005459782,2254005459808) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2359785/33554432:ℚ) (148844388182,148844388189) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (33291799/33554432:ℚ) (9876228129462,9876228129466) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (13369833/33554432:ℚ) (2326007388158,2326007388183) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (18087447/33554432:ℚ) (3755255241846,3755255241874) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw181,pw44,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (2490809/33554432:ℚ) (162154255100,162154255107) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (33422919/33554432:ℚ) (9937950344380,9937950344384) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (13238713/33554432:ℚ) (2289955848712,2289955848738) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (17956423/33554432:ℚ) (3712231320803,3712231320830) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw181,pw186,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (666901/8388608:ℚ) (180771521192,180771521199) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (8311531/8388608:ℚ) (9854760847616,9854760847620) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3222805/8388608:ℚ) (2195422055858,2195422055883) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (4575979/8388608:ℚ) (3826736459168,3826736459195) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw90,pw186,![pw191,pw192,pw193,pw194]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-25/64:ℚ) (-3/8:ℚ) pw28.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-25/64:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw57.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000010101010 : Fin 3 → ℚ := ![(107219/262144:ℚ), (5796249/8388608:ℚ), (-30351/65536:ℚ)]

private def mixed_011000010101010 : ℚ := (-1215/1024:ℚ)

private def form_011000010101010 : CornerBilinear := cornerBilinearOf 1 shift_011000010101010 mixed_011000010101010

private theorem check_011000010101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000010101010) (cross:=mixed_011000010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000010101010) (ps:=profiles) box_011000010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt34 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw18,pw163,pw47] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_011000010101011 : RayRectangle := box_01100001010101.half true true

private theorem check_011000010101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000010101011 :=
  adaptiveCornerCheck_omitted (r:=box_011000010101011) (main:=1) ![⟨(2182974299254,2182974299279),
    (5770253977045,5770253977105),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(162108753883,162108753890),
    (2116202734453,2116202734516),
    (2250731490695,2250731490759)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001010101 :=
  adaptiveCornerCheck_split box_01100001010101 true check_011000010101010 check_011000010101011

private theorem check_0110000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000101010 :=
  adaptiveCornerCheck_split box_0110000101010 false check_01100001010100 check_01100001010101

private def box_0110000101011 : RayRectangle := box_011000010101.half true true

private theorem check_0110000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000101011 :=
  adaptiveCornerCheck_omitted (r:=box_0110000101011) (main:=1) ![⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(3584357364111,3584357364138),
    (7025453282430,7025453282478),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000010101 :=
  adaptiveCornerCheck_split box_011000010101 true check_0110000101010 check_0110000101011

private theorem check_01100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001010 :=
  adaptiveCornerCheck_split box_01100001010 false check_011000010100 check_011000010101

private def box_01100001011 : RayRectangle := box_0110000101.half true true

private theorem check_01100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001011 :=
  adaptiveCornerCheck_omitted (r:=box_01100001011) (main:=1) ![⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000101 :=
  adaptiveCornerCheck_split box_0110000101 true check_01100001010 check_01100001011

private theorem check_011000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000010 :=
  adaptiveCornerCheck_split box_011000010 false check_0110000100 check_0110000101

private def box_011000011 : RayRectangle := box_01100001.half false true

private def box_0110000110 : RayRectangle := box_011000011.half false false

private def box_01100001100 : RayRectangle := box_0110000110.half true false

private def box_011000011000 : RayRectangle := box_01100001100.half false false

private def box_0110000110000 : RayRectangle := box_011000011000.half true false

private def pw195 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1401285/16777216:ℚ) (195480686864,195480686872) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (16686651/16777216:ℚ) (9914577407216,9914577407220) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (6382021/16777216:ℚ) (2161192732783,2161192732808) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (9084475/16777216:ℚ) (3782110319683,3782110319711) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw90,pw195,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1447019/16777216:ℚ) (205688747527,205688747536) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (16378773/16777216:ℚ) (9626209698022,9626209698027) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (6165611/16777216:ℚ) (2046196884046,2046196884071) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (9563029/16777216:ℚ) (4102720616730,4102720616757) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw200,pw44,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (3171591/33554432:ℚ) (237820432184,237820432193) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (33004281/33554432:ℚ) (9741382099507,9741382099511) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (12084487/33554432:ℚ) (1981685722559,1981685722583) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (18848505/33554432:ℚ) (4008756852779,4008756852807) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw200,pw195,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw209.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw57.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000110000 : Fin 3 → ℚ := ![(50233/131072:ℚ), (5718237/8388608:ℚ), (-3621/8192:ℚ)]

private def mixed_0110000110000 : ℚ := (-9133/8192:ℚ)

private def form_0110000110000 : CornerBilinear := cornerBilinearOf 1 shift_0110000110000 mixed_0110000110000

private theorem check_0110000110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000110000) (cross:=mixed_0110000110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000110000) (ps:=profiles) box_0110000110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw163,pw148] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0110000110001 : RayRectangle := box_011000011000.half true true

private def box_01100001100010 : RayRectangle := box_0110000110001.half false false

private def box_011000011000100 : RayRectangle := box_01100001100010.half true false

private def pw210 := cornerPower qLo qHi (11/128:ℚ) (204512365231,204512365239) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1469499/16777216:ℚ) (210776386448,210776386457) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16749509/16777216:ℚ) (9973837530953,9973837530957) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (6319163/16777216:ℚ) (2127552404919,2127552404945) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (9016261/16777216:ℚ) (3737197427230,3737197427258) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw90,pw210,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (23/64:ℚ) (1974967839573,1974967839597) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1492659/16777216:ℚ) (216065747682,216065747691) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (16595277/16777216:ℚ) (9828666163690,9828666163694) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (6211251/16777216:ℚ) (2070255698299,2070255698324) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (9255245/16777216:ℚ) (3895412960390,3895412960417) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw215,pw195,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (780993/8388608:ℚ) (232185925517,232185925526) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (8328511/8388608:ℚ) (9886689536717,9886689536721) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (3074753/8388608:ℚ) (2037732039650,2037732039675) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (4592959/8388608:ℚ) (3849267022664,3849267022692) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw215,pw210,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-23/64:ℚ) pw224.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-23/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw224 (B:=(23/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw225 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (11/128:ℚ) pw225.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((11/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw225 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000011000100 : Fin 3 → ℚ := ![(12707/32768:ℚ), (5743607/8388608:ℚ), (-14695/32768:ℚ)]

private def mixed_011000011000100 : ℚ := (-1113/1024:ℚ)

private def form_011000011000100 : CornerBilinear := cornerBilinearOf 1 shift_011000011000100 mixed_011000011000100

private theorem check_011000011000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000011000100) (cross:=mixed_011000011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000011000100) (ps:=profiles) box_011000011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw18,pw163,pw47] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_011000011000101 : RayRectangle := box_01100001100010.half true true

private theorem check_011000011000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011000101 :=
  adaptiveCornerCheck_omitted (r:=box_011000011000101) (main:=1) ![⟨(2043448135087,2043448135112),
    (5634096291049,5634096291111),
    (5495562684031,5495562684094)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(219440871062,219440871071),
    (2379780249978,2379780250044),
    (2504042796019,2504042796085)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100001100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001100010 :=
  adaptiveCornerCheck_split box_01100001100010 true check_011000011000100 check_011000011000101

private def box_01100001100011 : RayRectangle := box_0110000110001.half false true

private def pw226 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (3263983/33554432:ℚ) (248894198571,248894198580) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33436177/33554432:ℚ) (9944199190544,9944199190548) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (12176879/33554432:ℚ) (2005753111139,2005753111164) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (18231825/33554432:ℚ) (3802875728831,3802875728859) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw215,pw226,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (1727267/16777216:ℚ) (272314495223,272314495233) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (16622813/16777216:ℚ) (9854526882289,9854526882293) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (5921571/16777216:ℚ) (1919324806835,1919324806860) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (9282781/16777216:ℚ) (3913797934648,3913797934675) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw200,pw226,![pw231,pw232,pw233,pw234]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-23/64:ℚ) (-11/32:ℚ) pw209.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-23/64:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (3/32:ℚ) pw225.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw225 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100001100011 : Fin 3 → ℚ := ![(97261/262144:ℚ), (5696457/8388608:ℚ), (-114915/262144:ℚ)]

private def mixed_01100001100011 : ℚ := (-2139/2048:ℚ)

private def form_01100001100011 : CornerBilinear := cornerBilinearOf 1 shift_01100001100011 mixed_01100001100011

private theorem check_01100001100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001100011) (cross:=mixed_01100001100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001100011) (ps:=profiles) box_01100001100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt42 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw28,pw47] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0110000110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110001 :=
  adaptiveCornerCheck_split box_0110000110001 false check_01100001100010 check_01100001100011

private theorem check_011000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011000 :=
  adaptiveCornerCheck_split box_011000011000 true check_0110000110000 check_0110000110001

private def box_011000011001 : RayRectangle := box_01100001100.half false true

private def pw235 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (54953/524288:ℚ) (280159138519,280159138529) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (502103/524288:ℚ) (9337680252739,9337680252746) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (186025/524288:ℚ) (1935392646581,1935392646606) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (305495/524288:ℚ) (4248366597553,4248366597580) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw235,pw44,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (1922833/16777216:ℚ) (322776291180,322776291190) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (16427247/16777216:ℚ) (9671403348293,9671403348298) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5592849/16777216:ℚ) (1753215531917,1753215531940) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (9611503/16777216:ℚ) (4135730748696,4135730748724) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw235,pw226,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-11/32:ℚ) (-5/16:ℚ) pw244.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-11/32:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw244 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw57.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000011001 : Fin 3 → ℚ := ![(-281155/262144:ℚ), (381449/2097152:ℚ), (1256917/262144:ℚ)]

private def mixed_011000011001 : ℚ := (115911/8192:ℚ)

private def form_011000011001 : CornerBilinear := cornerBilinearOf 1 shift_011000011001 mixed_011000011001

private theorem check_011000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000011001) (cross:=mixed_011000011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000011001) (ps:=profiles) box_011000011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw28,pw148] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_01100001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001100 :=
  adaptiveCornerCheck_split box_01100001100 false check_011000011000 check_011000011001

private def box_01100001101 : RayRectangle := box_0110000110.half true true

private def box_011000011010 : RayRectangle := box_01100001101.half false false

private def box_0110000110100 : RayRectangle := box_011000011010.half true false

private def box_01100001101000 : RayRectangle := box_0110000110100.half false false

private theorem check_01100001101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001101000 :=
  adaptiveCornerCheck_omitted (r:=box_01100001101000) (main:=1) ![⟨(2043448135087,2043448135112),
    (5634096291049,5634096291111),
    (5495562684031,5495562684094)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(266507636803,266507636813),
    (2504042796019,2504042796085),
    (2740331535159,2740331535227)⟩,⟨(3669518874201,3669518874229),
    (7025453282430,7025453282478),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100001101001 : RayRectangle := box_0110000110100.half false true

private def box_011000011010010 : RayRectangle := box_01100001101001.half true false

private def box_0110000110100100 : RayRectangle := box_011000011010010.half false false

private theorem check_0110000110100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110100100 :=
  adaptiveCornerCheck_omitted (r:=box_0110000110100100) (main:=1) ![⟨(1941051715357,1941051715381),
    (5495562684031,5495562684094),
    (5425359397686,5425359397749)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(250445051085,250445051095),
    (2504042796019,2504042796085),
    (2624075193154,2624075193221)⟩,⟨(3842044763828,3842044763856),
    (7083989352498,7083989352546),
    (6966569100456,6966569100505)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000110100101 : RayRectangle := box_011000011010010.half false true

private def pw245 := cornerPower qLo qHi (45/128:ℚ) (1907352913248,1907352913272) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (839709/8388608:ℚ) (260455271348,260455271357) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8335331/8388608:ℚ) (9899524389472,9899524389475) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (3002397/8388608:ℚ) (1962253928525,1962253928549) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (4599779/8388608:ℚ) (3858330135167,3858330135195) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw245,pw226,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (13/128:ℚ) (266507636803,266507636813) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3501201/33554432:ℚ) (278168048088,278168048097) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (33461103/33554432:ℚ) (9955951398147,9955951398150) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (11889809/33554432:ℚ) (1931325611825,1931325611849) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (18256751/33554432:ℚ) (3811119523512,3811119523540) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw245,pw250,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (3597925/33554432:ℚ) (290445982037,290445982046) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (33364379/33554432:ℚ) (9910376230506,9910376230510) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (11724389/33554432:ℚ) (1888911209444,1888911209468) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (18422171/33554432:ℚ) (3865995726367,3865995726395) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw200,pw250,![pw255,pw256,pw257,pw258]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-45/128:ℚ) (-11/32:ℚ) pw209.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-45/128:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (13/128:ℚ) pw58.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((13/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000110100101 : Fin 3 → ℚ := ![(23843/65536:ℚ), (5687195/8388608:ℚ), (-57463/131072:ℚ)]

private def mixed_0110000110100101 : ℚ := (-513/512:ℚ)

private def form_0110000110100101 : CornerBilinear := cornerBilinearOf 1 shift_0110000110100101 mixed_0110000110100101

private theorem check_0110000110100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000110100101) (cross:=mixed_0110000110100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000110100101) (ps:=profiles) box_0110000110100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt47 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw28,pw47] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_011000011010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011010010 :=
  adaptiveCornerCheck_split box_011000011010010 false check_0110000110100100 check_0110000110100101

private def box_011000011010011 : RayRectangle := box_01100001101001.half true true

private theorem check_011000011010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011010011 :=
  adaptiveCornerCheck_omitted (r:=box_011000011010011) (main:=1) ![⟨(1907352913248,1907352913272),
    (5495562684031,5495562684094),
    (5354505562457,5354505562521)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(282935768015,282935768024),
    (2624075193154,2624075193221),
    (2740331535159,2740331535227)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100001101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001101001 :=
  adaptiveCornerCheck_split box_01100001101001 true check_011000011010010 check_011000011010011

private theorem check_0110000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110100 :=
  adaptiveCornerCheck_split box_0110000110100 false check_01100001101000 check_01100001101001

private def box_0110000110101 : RayRectangle := box_011000011010.half true true

private theorem check_0110000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110101 :=
  adaptiveCornerCheck_omitted (r:=box_0110000110101) (main:=1) ![⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(334358031722,334358031733),
    (2740331535159,2740331535227),
    (2962962962958,2962962963027)⟩,⟨(3584357364111,3584357364138),
    (7025453282430,7025453282478),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011010 :=
  adaptiveCornerCheck_split box_011000011010 true check_0110000110100 check_0110000110101

private def box_011000011011 : RayRectangle := box_01100001101.half false true

private def box_0110000110110 : RayRectangle := box_011000011011.half true false

private def pw259 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (1871273/16777216:ℚ) (309166244814,309166244824) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (16740951/16777216:ℚ) (9965761712041,9965761712044) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (5803433/16777216:ℚ) (1858989508084,1858989508108) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (9138775/16777216:ℚ) (3818003433570,3818003433597) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw200,pw259,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (1035391/8388608:ℚ) (363016220251,363016220262) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (8270721/8388608:ℚ) (9778178956847,9778178956852) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (2739327/8388608:ℚ) (1696818073028,1696818073052) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4731777/8388608:ℚ) (4035285799638,4035285799666) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw235,pw259,![pw264,pw265,pw266,pw267]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (7/64:ℚ) pw58.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000110110 : Fin 3 → ℚ := ![(22559/65536:ℚ), (5634389/8388608:ℚ), (-56307/131072:ℚ)]

private def mixed_0110000110110 : ℚ := (-3943/4096:ℚ)

private def form_0110000110110 : CornerBilinear := cornerBilinearOf 1 shift_0110000110110 mixed_0110000110110

private theorem check_0110000110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000110110) (cross:=mixed_0110000110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000110110) (ps:=profiles) box_0110000110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt53 pt49 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw28,pw148] (by decide +kernel) (gx:=gap27Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_0110000110111 : RayRectangle := box_011000011011.half true true

private def box_01100001101110 : RayRectangle := box_0110000110111.half false false

private def box_011000011011100 : RayRectangle := box_01100001101110.half true false

private def box_0110000110111000 : RayRectangle := box_011000011011100.half false false

private theorem check_0110000110111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110111000 :=
  adaptiveCornerCheck_omitted (r:=box_0110000110111000) (main:=1) ![⟨(1807570508933,1807570508957),
    (5354505562457,5354505562521),
    (5282980154145,5282980154210)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(316866225106,316866225116),
    (2740331535159,2740331535227),
    (2853188537374,2853188537442)⟩,⟨(3842044763828,3842044763856),
    (7083989352498,7083989352546),
    (6966569100456,6966569100505)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000110111001 : RayRectangle := box_011000011011100.half false true

private def pw268 := cornerPower qLo qHi (43/128:ℚ) (1774751145532,1774751145556) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (3841089/33554432:ℚ) (322167625607,322167625617) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (33383359/33554432:ℚ) (9919313287832,9919313287835) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (11443265/33554432:ℚ) (1817630579853,1817630579877) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (18441151/33554432:ℚ) (3872310628014,3872310628042) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw268,pw259,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (15/128:ℚ) (334358031722,334358031733) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1993939/16777216:ℚ) (341898316817,341898316828) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (16749357/16777216:ℚ) (9973694073989,9973694073993) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (5663955/16777216:ℚ) (1788675356233,1788675356257) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (9147181/16777216:ℚ) (3823571103926,3823571103953) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw268,pw273,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (21/64:ℚ) (1709780940572,1709780940595) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1970221/16777216:ℚ) (335474900563,335474900574) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (16642003/16777216:ℚ) (9872564194287,9872564194291) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (5640237/16777216:ℚ) (1776818317529,1776818317553) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (9301971/16777216:ℚ) (3926629413059,3926629413086) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw278,pw259,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (31939/262144:ℚ) (355629508503,355629508514) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (260925/262144:ℚ) (9926397711093,9926397711097) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (87235/262144:ℚ) (1748344476715,1748344476738) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (144189/262144:ℚ) (3877317672450,3877317672477) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw278,pw273,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-43/128:ℚ) (-21/64:ℚ) pw287.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-43/128:ℚ):ℝ) ((-21/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw287 (B:=(21/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw288 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (7/64:ℚ) (15/128:ℚ) pw288.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((7/64:ℚ):ℝ) ((15/128:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(7/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000110111001 : Fin 3 → ℚ := ![(45173/131072:ℚ), (2824379/4194304:ℚ), (-3565/8192:ℚ)]

private def mixed_0110000110111001 : ℚ := (-961/1024:ℚ)

private def form_0110000110111001 : CornerBilinear := cornerBilinearOf 1 shift_0110000110111001 mixed_0110000110111001

private theorem check_0110000110111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000110111001) (cross:=mixed_0110000110111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000110111001) (ps:=profiles) box_0110000110111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw209,pw47] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_011000011011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011011100 :=
  adaptiveCornerCheck_split box_011000011011100 false check_0110000110111000 check_0110000110111001

private def box_011000011011101 : RayRectangle := box_01100001101110.half true true

private theorem check_011000011011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011011101 :=
  adaptiveCornerCheck_omitted (r:=box_011000011011101) (main:=1) ![⟨(1774751145532,1774751145556),
    (5354505562457,5354505562521),
    (5210760961746,5210760961811)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(352194299206,352194299217),
    (2853188537374,2853188537442),
    (2962962962958,2962962963027)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100001101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001101110 :=
  adaptiveCornerCheck_split box_01100001101110 true check_011000011011100 check_011000011011101

private def box_01100001101111 : RayRectangle := box_0110000110111.half false true

private def pw289 := cornerPower qLo qHi (1059267/8388608:ℚ) (376373324073,376373324084) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (8377917/8388608:ℚ) (9979807714620,9979807714624) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2763203/8388608:ℚ) (1720318532969,1720318532992) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (4576829/8388608:ℚ) (3827863153325,3827863153353) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw278,pw26,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (4441939/33554432:ℚ) (405622379384,405622379395) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (33306797/33554432:ℚ) (9883280959313,9883280959317) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (10733395/33554432:ℚ) (1642189636924,1642189636947) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (18626733/33554432:ℚ) (3934256397635,3934256397662) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw235,pw26,![pw293,pw294,pw295,pw296]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-21/64:ℚ) (-5/16:ℚ) pw244.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-21/64:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw244 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (7/64:ℚ) (1/8:ℚ) pw288.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((7/64:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(7/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100001101111 : Fin 3 → ℚ := ![(87265/262144:ℚ), (11240697/16777216:ℚ), (-113211/262144:ℚ)]

private def mixed_01100001101111 : ℚ := (-3749/4096:ℚ)

private def form_01100001101111 : CornerBilinear := cornerBilinearOf 1 shift_01100001101111 mixed_01100001101111

private theorem check_01100001101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001101111) (cross:=mixed_01100001101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001101111) (ps:=profiles) box_01100001101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw209,pw148] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_0110000110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110111 :=
  adaptiveCornerCheck_split box_0110000110111 false check_01100001101110 check_01100001101111

private theorem check_011000011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011011 :=
  adaptiveCornerCheck_split box_011000011011 true check_0110000110110 check_0110000110111

private theorem check_01100001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001101 :=
  adaptiveCornerCheck_split box_01100001101 false check_011000011010 check_011000011011

private theorem check_0110000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000110 :=
  adaptiveCornerCheck_split box_0110000110 true check_01100001100 check_01100001101

private def box_0110000111 : RayRectangle := box_011000011.half false true

private def pw297 := cornerPower qLo qHi (5554409/33554432:ℚ) (578051742442,578051742457) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (32194327/33554432:ℚ) (9365206693904,9365206693911) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (9748713/33554432:ℚ) (1409898986411,1409898986432) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (19611415/33554432:ℚ) (4268957411421,4268957411449) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw297,pw298,pw299,pw300]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw57.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000111 : Fin 3 → ℚ := ![(276279/524288:ℚ), (11705081/16777216:ℚ), (-1417501/1048576:ℚ)]

private def mixed_0110000111 : ℚ := (-154113/32768:ℚ)

private def form_0110000111 : CornerBilinear := cornerBilinearOf 1 shift_0110000111 mixed_0110000111

private theorem check_0110000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000111) (cross:=mixed_0110000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000111) (ps:=profiles) box_0110000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt60 pt36 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw18,pw28,pw99] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_011000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011 :=
  adaptiveCornerCheck_split box_011000011 false check_0110000110 check_0110000111

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_split box_01100001 false check_011000010 check_011000011

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 true check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half true true

private def box_01100010 : RayRectangle := box_0110001.half false false

private theorem check_01100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100010 :=
  adaptiveCornerCheck_omitted (r:=box_01100010) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100011 : RayRectangle := box_0110001.half false true

private def box_011000110 : RayRectangle := box_01100011.half true false

private def box_0110001100 : RayRectangle := box_011000110.half false false

private def box_01100011000 : RayRectangle := box_0110001100.half true false

private def box_011000110000 : RayRectangle := box_01100011000.half false false

private theorem check_011000110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110000 :=
  adaptiveCornerCheck_omitted (r:=box_011000110000) (main:=1) ![⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (2962962962958,2962962963027),
    (3376097236044,3376097236114)⟩,⟨(3333333333331,3333333333358),
    (6907329645557,6907329645606),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000110001 : RayRectangle := box_01100011000.half false true

private def box_0110001100010 : RayRectangle := box_011000110001.half true false

private def box_01100011000100 : RayRectangle := box_0110001100010.half false false

private theorem check_01100011000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011000100 :=
  adaptiveCornerCheck_omitted (r:=box_01100011000100) (main:=1) ![⟨(1774751145532,1774751145556),
    (5354505562457,5354505562521),
    (5210760961746,5210760961811)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(407724319354,407724319366),
    (2962962962958,2962962963027),
    (3174304101681,3174304101751)⟩,⟨(3669518874201,3669518874229),
    (7025453282430,7025453282478),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100011000101 : RayRectangle := box_0110001100010.half false true

private def box_011000110001010 : RayRectangle := box_01100011000101.half true false

private def box_0110001100010100 : RayRectangle := box_011000110001010.half false false

private theorem check_0110001100010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001100010100 :=
  adaptiveCornerCheck_omitted (r:=box_0110001100010100) (main:=1) ![⟨(1677632282474,1677632282497),
    (5210760961746,5210760961811),
    (5137824490438,5137824490504)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(388881795969,388881795981),
    (2962962962958,2962962963027),
    (3069924286911,3069924286980)⟩,⟨(3842044763828,3842044763856),
    (7083989352498,7083989352546),
    (6966569100456,6966569100505)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110001100010101 : RayRectangle := box_011000110001010.half false true

private def pw301 := cornerPower qLo qHi (41/128:ℚ) (1645709407092,1645709407115) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (4339111/33554432:ℚ) (390840840886,390840840898) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33409625/33554432:ℚ) (9931685986184,9931685986188) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (10892711/33554432:ℚ) (1680990561086,1680990561110) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (18467417/33554432:ℚ) (3881055952800,3881055952828) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw301,pw26,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (17/128:ℚ) (407724319354,407724319366) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (280625/2097152:ℚ) (412600384217,412600384229) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2095055/2097152:ℚ) (9984156159448,9984156159451) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (673841/2097152:ℚ) (1653859507452,1653859507475) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1144783/2097152:ℚ) (3830916446826,3830916446854) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw301,pw306,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (4593735/33554432:ℚ) (427810872673,427810872685) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (33417145/33554432:ℚ) (9935229358601,9935229358604) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (10623047/33554432:ℚ) (1615511228539,1615511228562) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (18474937/33554432:ℚ) (3883561094514,3883561094541) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw235,pw306,![pw311,pw312,pw313,pw314]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-41/128:ℚ) (-5/16:ℚ) pw244.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-41/128:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw244 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (17/128:ℚ) pw45.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((17/128:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001100010101 : Fin 3 → ℚ := ![(10689/32768:ℚ), (11231373/16777216:ℚ), (-14251/32768:ℚ)]

private def mixed_0110001100010101 : ℚ := (-907/1024:ℚ)

private def form_0110001100010101 : CornerBilinear := cornerBilinearOf 1 shift_0110001100010101 mixed_0110001100010101

private theorem check_0110001100010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001100010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001100010101) (cross:=mixed_0110001100010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001100010101) (ps:=profiles) box_0110001100010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt60 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw209,pw47] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_011000110001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110001010 :=
  adaptiveCornerCheck_split box_011000110001010 false check_0110001100010100 check_0110001100010101

private def box_011000110001011 : RayRectangle := box_01100011000101.half true true

private theorem check_011000110001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110001011 :=
  adaptiveCornerCheck_omitted (r:=box_011000110001011) (main:=1) ![⟨(1645709407092,1645709407115),
    (5210760961746,5210760961811),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(426893862646,426893862658),
    (3069924286911,3069924286980),
    (3174304101681,3174304101751)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100011000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011000101 :=
  adaptiveCornerCheck_split box_01100011000101 true check_011000110001010 check_011000110001011

private theorem check_0110001100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001100010 :=
  adaptiveCornerCheck_split box_0110001100010 false check_01100011000100 check_01100011000101

private def box_0110001100011 : RayRectangle := box_011000110001.half true true

private theorem check_0110001100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001100011 :=
  adaptiveCornerCheck_omitted (r:=box_0110001100011) (main:=1) ![⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(486326261651,486326261664),
    (3174304101681,3174304101751),
    (3376097236044,3376097236114)⟩,⟨(3584357364111,3584357364138),
    (7025453282430,7025453282478),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110001 :=
  adaptiveCornerCheck_split box_011000110001 true check_0110001100010 check_0110001100011

private theorem check_01100011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011000 :=
  adaptiveCornerCheck_split box_01100011000 false check_011000110000 check_011000110001

private def box_01100011001 : RayRectangle := box_0110001100.half true true

private theorem check_01100011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011001 :=
  adaptiveCornerCheck_omitted (r:=box_01100011001) (main:=1) ![⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001100 :=
  adaptiveCornerCheck_split box_0110001100 true check_01100011000 check_01100011001

private def box_0110001101 : RayRectangle := box_011000110.half false true

private def box_01100011010 : RayRectangle := box_0110001101.half true false

private def box_011000110100 : RayRectangle := box_01100011010.half false false

private def box_0110001101000 : RayRectangle := box_011000110100.half true false

private def pw315 := cornerPower qLo qHi (9/64:ℚ) (446386514298,446386514310) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (2373285/16777216:ℚ) (450588805917,450588805929) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (16763227/16777216:ℚ) (9986787657365,9986787657368) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (5256869/16777216:ℚ) (1589243355653,1589243355676) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (9161051/16777216:ℚ) (3832764370943,3832764370971) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw235,pw315,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (4861041/33554432:ℚ) (467933135548,467933135561) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (32887695/33554432:ℚ) (9686898405896,9686898405901) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (10103921/33554432:ℚ) (1492184507456,1492184507478) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (19256207/33554432:ℚ) (4147057891908,4147057891936) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw320,pw26,![pw321,pw322,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (2586359/16777216:ℚ) (516370204447,516370204461) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (16550153/16777216:ℚ) (9786341744568,9786341744572) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (4945655/16777216:ℚ) (1442725170800,1442725170822) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (9472265/16777216:ℚ) (4041174560674,4041174560701) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw320,pw315,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw329.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw329 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (9/64:ℚ) pw45.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((9/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001101000 : Fin 3 → ℚ := ![(80777/262144:ℚ), (11144985/16777216:ℚ), (-112947/262144:ℚ)]

private def mixed_0110001101000 : ℚ := (-3523/4096:ℚ)

private def form_0110001101000 : CornerBilinear := cornerBilinearOf 1 shift_0110001101000 mixed_0110001101000

private theorem check_0110001101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001101000) (cross:=mixed_0110001101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001101000) (ps:=profiles) box_0110001101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw209,pw148] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_0110001101001 : RayRectangle := box_011000110100.half true true

private def box_01100011010010 : RayRectangle := box_0110001101001.half false false

private def box_011000110100100 : RayRectangle := box_01100011010010.half true false

private def box_0110001101001000 : RayRectangle := box_011000110100100.half false false

private theorem check_0110001101001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101001000 :=
  adaptiveCornerCheck_omitted (r:=box_0110001101001000) (main:=1) ![⟨(1551306964695,1551306964718),
    (5064145854069,5064145854135),
    (4989698655708,4989698655774)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(466198517835,466198517848),
    (3174304101681,3174304101751),
    (3276303236396,3276303236466)⟩,⟨(3842044763828,3842044763856),
    (7083989352498,7083989352546),
    (6966569100456,6966569100505)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110001101001001 : RayRectangle := box_011000110100100.half false true

private def pw330 := cornerPower qLo qHi (39/128:ℚ) (1520298809160,1520298809182) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (4851963/33554432:ℚ) (466548847900,466548847912) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (33421061/33554432:ℚ) (9937074735645,9937074735648) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (10356987/33554432:ℚ) (1551852907175,1551852907197) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (18478853/33554432:ℚ) (3884865869952,3884865869980) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw330,pw315,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (19/128:ℚ) (486326261651,486326261664) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (5006681/33554432:ℚ) (490347571695,490347571708) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (33528487/33554432:ℚ) (9987747504928,9987747504931) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (10249561/33554432:ℚ) (1526418355294,1526418355316) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (18324135/33554432:ℚ) (3833438444497,3833438444524) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw330,pw335,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (19/64:ℚ) (1458978784957,1458978784979) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (4958119/33554432:ℚ) (482830750887,482830750899) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (33314905/33554432:ℚ) (9887094531070,9887094531074) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (10200999/33554432:ℚ) (1514971630838,1514971630860) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (18634841/33554432:ℚ) (3936971048527,3936971048555) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw340,pw315,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (5113701/33554432:ℚ) (507063744262,507063744276) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (33421467/33554432:ℚ) (9937266066446,9937266066450) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (10094437/33554432:ℚ) (1489965167357,1489965167379) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (18479259/33554432:ℚ) (3885001154699,3885001154727) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw340,pw335,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (-39/128:ℚ) (-19/64:ℚ) pw349.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-39/128:ℚ):ℝ) ((-19/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw349 (B:=(19/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw350 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (9/64:ℚ) (19/128:ℚ) pw350.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((9/64:ℚ):ℝ) ((19/128:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw350 (B:=(9/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001101001001 : Fin 3 → ℚ := ![(10117/32768:ℚ), (11176621/16777216:ℚ), (-28671/65536:ℚ)]

private def mixed_0110001101001001 : ℚ := (-27/32:ℚ)

private def form_0110001101001001 : CornerBilinear := cornerBilinearOf 1 shift_0110001101001001 mixed_0110001101001001

private theorem check_0110001101001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001101001001) (cross:=mixed_0110001101001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001101001001) (ps:=profiles) box_0110001101001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw244,pw47] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_011000110100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110100100 :=
  adaptiveCornerCheck_split box_011000110100100 false check_0110001101001000 check_0110001101001001

private def box_011000110100101 : RayRectangle := box_01100011010010.half true true

private theorem check_011000110100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110100101 :=
  adaptiveCornerCheck_omitted (r:=box_011000110100101) (main:=1) ![⟨(1520298809160,1520298809182),
    (5064145854069,5064145854135),
    (4914454854596,4914454854663)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(506766269719,506766269732),
    (3276303236396,3276303236466),
    (3376097236044,3376097236114)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100011010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011010010 :=
  adaptiveCornerCheck_split box_01100011010010 true check_011000110100100 check_011000110100101

private def box_01100011010011 : RayRectangle := box_0110001101001.half false true

private def pw351 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (5270245/33554432:ℚ) (531885797620,531885797633) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (33527067/33554432:ℚ) (9987077071663,9987077071666) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (9988837/33554432:ℚ) (1465336317218,1465336317240) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (18322715/33554432:ℚ) (3832967616257,3832967616285) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw340,pw351,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower qLo qHi (5488233/33554432:ℚ) (567174223791,567174223805) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (33309079/33554432:ℚ) (9884354235777,9884354235781) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (9682537/33554432:ℚ) (1394760017664,1394760017685) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (18629015/33554432:ℚ) (3935020367386,3935020367413) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw320,pw351,![pw356,pw357,pw358,pw359]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-19/64:ℚ) (-9/32:ℚ) pw329.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-19/64:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw329 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (9/64:ℚ) (5/32:ℚ) pw350.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((9/64:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw350 (B:=(9/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100011010011 : Fin 3 → ℚ := ![(39023/131072:ℚ), (11130369/16777216:ℚ), (-114373/262144:ℚ)]

private def mixed_01100011010011 : ℚ := (-3389/4096:ℚ)

private def form_01100011010011 : CornerBilinear := cornerBilinearOf 1 shift_01100011010011 mixed_01100011010011

private theorem check_01100011010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100011010011) (cross:=mixed_01100011010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100011010011) (ps:=profiles) box_01100011010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt67 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw18,pw244,pw148] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_0110001101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101001 :=
  adaptiveCornerCheck_split box_0110001101001 false check_01100011010010 check_01100011010011

private theorem check_011000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110100 :=
  adaptiveCornerCheck_split box_011000110100 true check_0110001101000 check_0110001101001

private def box_011000110101 : RayRectangle := box_01100011010.half false true

private def pw360 := cornerPower qLo qHi (2966593/16777216:ℚ) (641765047525,641765047540) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (16432063/16777216:ℚ) (9675897703722,9675897703728) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (4539457/16777216:ℚ) (1259480494063,1259480494083) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (9616319/16777216:ℚ) (4139015708492,4139015708520) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw351,![pw360,pw361,pw362,pw363]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw45.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000110101 : Fin 3 → ℚ := ![(-290685/131072:ℚ), (-758309/16777216:ℚ), (2132831/524288:ℚ)]

private def mixed_011000110101 : ℚ := (248415/16384:ℚ)

private def form_011000110101 : CornerBilinear := cornerBilinearOf 1 shift_011000110101 mixed_011000110101

private theorem check_011000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000110101) (cross:=mixed_011000110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000110101) (ps:=profiles) box_011000110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt73 pt61 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw18,pw244,pw148] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_01100011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011010 :=
  adaptiveCornerCheck_split box_01100011010 false check_011000110100 check_011000110101

private def box_01100011011 : RayRectangle := box_0110001101.half true true

private def box_011000110110 : RayRectangle := box_01100011011.half false false

private def box_0110001101100 : RayRectangle := box_011000110110.half false false

private theorem check_0110001101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101100 :=
  adaptiveCornerCheck_omitted (r:=box_0110001101100) (main:=1) ![⟨(1520298809160,1520298809182),
    (5064145854069,5064145854135),
    (4914454854596,4914454854663)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(3584357364111,3584357364138),
    (7025453282430,7025453282478),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110001101101 : RayRectangle := box_011000110110.half false true

private def box_01100011011010 : RayRectangle := box_0110001101101.half true false

private def box_011000110110100 : RayRectangle := box_01100011011010.half false false

private theorem check_011000110110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110110100 :=
  adaptiveCornerCheck_omitted (r:=box_011000110110100) (main:=1) ![⟨(1428669427609,1428669427630),
    (4914454854596,4914454854663),
    (4838384617552,4838384617619)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(569926980189,569926980203),
    (3376097236044,3376097236114),
    (3569670374969,3569670375039)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000110110101 : RayRectangle := box_01100011011010.half false true

private def box_0110001101101010 : RayRectangle := box_011000110110101.half true false

private def pw364 := cornerPower qLo qHi (37/128:ℚ) (1398595553510,1398595553531) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (5378865/33554432:ℚ) (549364899092,549364899106) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (33418447/33554432:ℚ) (9935842899444,9935842899448) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (9835313/33554432:ℚ) (1429801279996,1429801280018) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (18476239/33554432:ℚ) (3883994891073,3883994891101) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw364,pw351,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (21/128:ℚ) (569926980189,569926980203) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (173037/1048576:ℚ) (575213086113,575213086127) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (1047571/1048576:ℚ) (9984813301796,9984813301799) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (304109/1048576:ℚ) (1405952647446,1405952647468) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (572435/1048576:ℚ) (3831377899754,3831377899782) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw364,pw369,![pw370,pw371,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (2823689/16777216:ℚ) (593461721446,593461721460) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (16706039/16777216:ℚ) (9932841771692,9932841771696) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (4789769/16777216:ℚ) (1371317351943,1371317351965) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (9234935/16777216:ℚ) (3881873056467,3881873056495) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw320,pw369,![pw374,pw375,pw376,pw377]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (-37/128:ℚ) (-9/32:ℚ) pw329.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-37/128:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw329 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (21/128:ℚ) pw46.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((21/128:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001101101010 : Fin 3 → ℚ := ![(2389/8192:ℚ), (11129355/16777216:ℚ), (-57809/131072:ℚ)]

private def mixed_0110001101101010 : ℚ := (-413/512:ℚ)

private def form_0110001101101010 : CornerBilinear := cornerBilinearOf 1 shift_0110001101101010 mixed_0110001101101010

private theorem check_0110001101101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001101101010) (cross:=mixed_0110001101101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001101101010) (ps:=profiles) box_0110001101101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw18,pw244,pw47] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_0110001101101011 : RayRectangle := box_011000110110101.half true true

private theorem check_0110001101101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101101011 :=
  adaptiveCornerCheck_omitted (r:=box_0110001101101011) (main:=1) ![⟨(1368758478269,1368758478290),
    (4838384617552,4838384617619),
    (4761456152524,4761456152591)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(591583715176,591583715190),
    (3473840641162,3473840641232),
    (3569670374969,3569670375039)⟩,⟨(3842044763828,3842044763856),
    (7083989352498,7083989352546),
    (6966569100456,6966569100505)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000110110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110110101 :=
  adaptiveCornerCheck_split box_011000110110101 true check_0110001101101010 check_0110001101101011

private theorem check_01100011011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011011010 :=
  adaptiveCornerCheck_split box_01100011011010 false check_011000110110100 check_011000110110101

private def box_01100011011011 : RayRectangle := box_0110001101101.half true true

private theorem check_01100011011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011011011 :=
  adaptiveCornerCheck_omitted (r:=box_01100011011011) (main:=1) ![⟨(1398595553510,1398595553531),
    (4914454854596,4914454854663),
    (4761456152524,4761456152591)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(658322613190,658322613205),
    (3569670374969,3569670375039),
    (3756064194031,3756064194101)⟩,⟨(3669518874201,3669518874229),
    (7025453282430,7025453282478),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110001101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101101 :=
  adaptiveCornerCheck_split box_0110001101101 true check_01100011011010 check_01100011011011

private theorem check_011000110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110110 :=
  adaptiveCornerCheck_split box_011000110110 false check_0110001101100 check_0110001101101

private def box_011000110111 : RayRectangle := box_01100011011.half false true

private def box_0110001101110 : RayRectangle := box_011000110111.half false false

private def box_01100011011100 : RayRectangle := box_0110001101110.half true false

private def pw378 := cornerPower qLo qHi (11/64:ℚ) (613537095697,613537095711) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (5807423/33554432:ℚ) (620338552027,620338552042) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (33514177/33554432:ℚ) (9980991997065,9980991997068) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (9477439/33554432:ℚ) (1348224586335,1348224586357) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (18309825/33554432:ℚ) (3828694665832,3828694665860) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw320,pw378,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (17/64:ℚ) (1223172958066,1223172958086) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (5709213/33554432:ℚ) (603793752748,603793752763) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (33088099/33554432:ℚ) (9780622094549,9780622094554) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (9379229/33554432:ℚ) (1326148312489,1326148312510) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (18932323/33554432:ℚ) (4037048174701,4037048174729) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw383,pw351,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower qLo qHi (6031655/33554432:ℚ) (658728132604,658728132619) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (33289945/33554432:ℚ) (9875356412500,9875356412504) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (9177383/33554432:ℚ) (1281199978299,1281199978320) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (18609881/33554432:ℚ) (3928616367007,3928616367035) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw383,pw378,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-17/64:ℚ) pw392.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-17/64:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw392 (B:=(17/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (11/64:ℚ) pw46.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((11/64:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100011011100 : Fin 3 → ℚ := ![(18421/65536:ℚ), (11088603/16777216:ℚ), (-57791/131072:ℚ)]

private def mixed_01100011011100 : ℚ := (-813/1024:ℚ)

private def form_01100011011100 : CornerBilinear := cornerBilinearOf 1 shift_01100011011100 mixed_01100011011100

private theorem check_01100011011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100011011100) (cross:=mixed_01100011011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100011011100) (ps:=profiles) box_01100011011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw18,pw244,pw148] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_01100011011101 : RayRectangle := box_0110001101110.half true true

private def box_011000110111010 : RayRectangle := box_01100011011101.half false false

private theorem check_011000110111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110111010 :=
  adaptiveCornerCheck_omitted (r:=box_011000110111010) (main:=1) ![⟨(1309800114653,1309800114674),
    (4761456152524,4761456152591),
    (4683635521618,4683635521686)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(658322613190,658322613205),
    (3569670374969,3569670375039),
    (3756064194031,3756064194101)⟩,⟨(3798639318185,3798639318213),
    (7083989352498,7083989352546),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000110111011 : RayRectangle := box_01100011011101.half false true

private def box_0110001101110110 : RayRectangle := box_011000110111011.half true false

private def pw393 := cornerPower qLo qHi (35/128:ℚ) (1280681587941,1280681587962) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (2959585/16777216:ℚ) (639363833295,639363833310) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (16701215/16777216:ℚ) (9928296188243,9928296188246) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (4663521/16777216:ℚ) (1314472196783,1314472196804) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (9230111/16777216:ℚ) (3878659637042,3878659637070) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw393,pw378,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (23/128:ℚ) (658322613190,658322613205) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (6080897/33554432:ℚ) (667272088533,667272088548) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (33502847/33554432:ℚ) (9975644493245,9975644493248) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (9226625/33554432:ℚ) (1292112704409,1292112704430) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (18298495/33554432:ℚ) (3824940297947,3824940297974) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw393,pw398,![pw399,pw400,pw401,pw402]⟩

private def pw403 := cornerPower qLo qHi (6194177/33554432:ℚ) (687081035280,687081035296) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (33389567/33554432:ℚ) (9922237075931,9922237075935) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (9077761/33554432:ℚ) (1259226987206,1259226987227) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (18447359/33554432:ℚ) (3874376938695,3874376938723) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw383,pw398,![pw403,pw404,pw405,pw406]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (-35/128:ℚ) (-17/64:ℚ) pw392.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-35/128:ℚ):ℝ) ((-17/64:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw392 (B:=(17/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw407 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (11/64:ℚ) (23/128:ℚ) pw407.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((11/64:ℚ):ℝ) ((23/128:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw407 (B:=(11/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001101110110 : Fin 3 → ℚ := ![(36077/131072:ℚ), (11091215/16777216:ℚ), (-3655/8192:ℚ)]

private def mixed_0110001101110110 : ℚ := (-795/1024:ℚ)

private def form_0110001101110110 : CornerBilinear := cornerBilinearOf 1 shift_0110001101110110 mixed_0110001101110110

private theorem check_0110001101110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001101110110) (cross:=mixed_0110001101110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001101110110) (ps:=profiles) box_0110001101110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw18,pw329,pw47] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_0110001101110111 : RayRectangle := box_011000110111011.half true true

private theorem check_0110001101110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110001101110111) (main:=1) ![⟨(1251805385236,1251805385257),
    (4683635521618,4683635521686),
    (4604886430369,4604886430437)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(681149378361,681149378376),
    (3663708456019,3663708456089),
    (3756064194031,3756064194101)⟩,⟨(3842044763828,3842044763856),
    (7083989352498,7083989352546),
    (6966569100456,6966569100505)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000110111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110111011 :=
  adaptiveCornerCheck_split box_011000110111011 true check_0110001101110110 check_0110001101110111

private theorem check_01100011011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011011101 :=
  adaptiveCornerCheck_split box_01100011011101 false check_011000110111010 check_011000110111011

private theorem check_0110001101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101110 :=
  adaptiveCornerCheck_split box_0110001101110 true check_01100011011100 check_01100011011101

private def box_0110001101111 : RayRectangle := box_011000110111.half false true

private def pw408 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (6357543/33554432:ℚ) (716023150201,716023150217) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (33488345/33554432:ℚ) (9968801420574,9968801420577) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (8978983/33554432:ℚ) (1237578975140,1237578975161) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (18283993/33554432:ℚ) (3820136823442,3820136823470) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw383,pw408,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower qLo qHi (3293933/16777216:ℚ) (757571056154,757571056171) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (16629011/16777216:ℚ) (9860351255284,9860351255288) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (4342509/16777216:ℚ) (1173978190378,1173978190398) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (9288979/16777216:ℚ) (3917940559956,3917940559984) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw13,pw408,![pw413,pw414,pw415,pw416]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (-17/64:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-17/64:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001101111 : Fin 3 → ℚ := ![(69921/262144:ℚ), (5520931/8388608:ℚ), (-28999/65536:ℚ)]

private def mixed_0110001101111 : ℚ := (-3175/4096:ℚ)

private def form_0110001101111 : CornerBilinear := cornerBilinearOf 1 shift_0110001101111 mixed_0110001101111

private theorem check_0110001101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001101111) (cross:=mixed_0110001101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001101111) (ps:=profiles) box_0110001101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt84 pt74 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw18,pw329,pw148] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_011000110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110111 :=
  adaptiveCornerCheck_split box_011000110111 false check_0110001101110 check_0110001101111

private theorem check_01100011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011011 :=
  adaptiveCornerCheck_split box_01100011011 false check_011000110110 check_011000110111

private theorem check_0110001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001101 :=
  adaptiveCornerCheck_split box_0110001101 true check_01100011010 check_01100011011

private theorem check_011000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000110 :=
  adaptiveCornerCheck_split box_011000110 false check_0110001100 check_0110001101

private def box_011000111 : RayRectangle := box_01100011.half true true

private def box_0110001110 : RayRectangle := box_011000111.half false false

private theorem check_0110001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001110 :=
  adaptiveCornerCheck_omitted (r:=box_0110001110) (main:=1) ![⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110001111 : RayRectangle := box_011000111.half false true

private def box_01100011110 : RayRectangle := box_0110001111.half false false

private theorem check_01100011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011110 :=
  adaptiveCornerCheck_omitted (r:=box_01100011110) (main:=1) ![⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100011111 : RayRectangle := box_0110001111.half false true

private def box_011000111110 : RayRectangle := box_01100011111.half true false

private theorem check_011000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000111110 :=
  adaptiveCornerCheck_omitted (r:=box_011000111110) (main:=1) ![⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000111111 : RayRectangle := box_01100011111.half true true

private theorem check_011000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000111111 :=
  adaptiveCornerCheck_omitted (r:=box_011000111111) (main:=1) ![⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(3333333333331,3333333333358),
    (6907329645557,6907329645606),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011111 :=
  adaptiveCornerCheck_split box_01100011111 true check_011000111110 check_011000111111

private theorem check_0110001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001111 :=
  adaptiveCornerCheck_split box_0110001111 false check_01100011110 check_01100011111

private theorem check_011000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000111 :=
  adaptiveCornerCheck_split box_011000111 false check_0110001110 check_0110001111

private theorem check_01100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011 :=
  adaptiveCornerCheck_split box_01100011 true check_011000110 check_011000111

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_split box_0110001 false check_01100010 check_01100011

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def box_011010000 : RayRectangle := box_01101000.half true false

private def pw417 := cornerPower qLo qHi (4795981/33554432:ℚ) (458045761063,458045761076) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (28758451/33554432:ℚ) (7831270688046,7831270688062) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (8990285/33554432:ℚ) (1240048878134,1240048878155) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (24564147/33554432:ℚ) (6099857310514,6099857310537) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw26,pw61,![pw417,pw418,pw419,pw420]⟩

private def pw421 := cornerPower qLo qHi (6079717/33554432:ℚ) (667066872324,667066872339) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (29571867/33554432:ℚ) (8185237572806,8185237572820) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (8176869/33554432:ℚ) (1066988831309,1066988831328) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (23280411/33554432:ℚ) (5602379764314,5602379764339) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw26,pw44,![pw421,pw422,pw423,pw424]⟩

private def gap56Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap56 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw425 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_011010000 : Fin 3 → ℚ := ![(228963/1048576:ℚ), (10342009/16777216:ℚ), (-354415/1048576:ℚ)]

private def mixed_011010000 : ℚ := (-119255/131072:ℚ)

private def form_011010000 : CornerBilinear := cornerBilinearOf 1 shift_011010000 mixed_011010000

private theorem check_011010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010000) (cross:=mixed_011010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010000) (ps:=profiles) box_011010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt36 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw425,pw28,pw121] (by decide +kernel) (gx:=gap3Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_011010001 : RayRectangle := box_01101000.half true true

private def pw426 := cornerPower qLo qHi (3709309/16777216:ℚ) (914477383222,914477383240) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (15165059/16777216:ℚ) (8520371196291,8520371196303) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (10970755/16777216:ℚ) (5100359182906,5100359182932) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw426,pw427,pw426,pw428]⟩

private def shift_011010001 : Fin 3 → ℚ := ![(444399/2097152:ℚ), (10383647/16777216:ℚ), (-396053/1048576:ℚ)]

private def mixed_011010001 : ℚ := (-413/512:ℚ)

private def form_011010001 : CornerBilinear := cornerBilinearOf 1 shift_011010001 mixed_011010001

private theorem check_011010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010001) (cross:=mixed_011010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010001) (ps:=profiles) box_011010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt61 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw29,pw209,pw84] (by decide +kernel) (gx:=gap3Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_01101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_split box_01101000 true check_011010000 check_011010001

private def box_01101001 : RayRectangle := box_0110100.half true true

private def box_011010010 : RayRectangle := box_01101001.half false false

private def box_0110100100 : RayRectangle := box_011010010.half true false

private def pw429 := cornerPower qLo qHi (6463101/33554432:ℚ) (734957353756,734957353772) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (31285635/33554432:ℚ) (8949717895383,8949717895393) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (8560253/33554432:ℚ) (1147360595584,1147360595604) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (20799875/33554432:ℚ) (4686196109618,4686196109645) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw408,pw26,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (1884653/8388608:ℚ) (938031870115,938031870133) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (8076819/8388608:ℚ) (9417336318169,9417336318176) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (4931091/8388608:ℚ) (4307991554312,4307991554339) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw408,pw408,![pw433,pw434,pw433,pw435]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw77.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100100 : Fin 3 → ℚ := ![(27999/131072:ℚ), (9991385/16777216:ℚ), (-153097/1048576:ℚ)]

private def mixed_0110100100 : ℚ := (-21027/32768:ℚ)

private def form_0110100100 : CornerBilinear := cornerBilinearOf 1 shift_0110100100 mixed_0110100100

private theorem check_0110100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100100) (cross:=mixed_0110100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100100) (ps:=profiles) box_0110100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt85 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw18,pw244,pw99] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_0110100101 : RayRectangle := box_011010010.half true true

private def box_01101001010 : RayRectangle := box_0110100101.half false false

private def box_011010010100 : RayRectangle := box_01101001010.half true false

private def box_0110100101000 : RayRectangle := box_011010010100.half false false

private def box_01101001010000 : RayRectangle := box_0110100101000.half true false

private def pw436 := cornerPower qLo qHi (13/64:ℚ) (799522910413,799522910430) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (6920139/33554432:ℚ) (819019268127,819019268144) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (33450037/33554432:ℚ) (9950733325028,9950733325031) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (8493003/33554432:ℚ) (1133106998780,1133106998799) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (18245685/33554432:ℚ) (3807458843834,3807458843862) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw13,pw436,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (15/64:ℚ) (1003074095170,1003074095188) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (6821119/33554432:ℚ) (800522485108,800522485125) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (33024769/33554432:ℚ) (9750968326255,9750968326260) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (8393983/33554432:ℚ) (1112239727688,1112239727707) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (18868993/33554432:ℚ) (4015665442345,4015665442372) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw441,pw408,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower qLo qHi (447277/2097152:ℚ) (863784916304,863784916321) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (2075859/2097152:ℚ) (9839552670669,9839552670673) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (512813/2097152:ℚ) (1072814384610,1072814384630) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (1158355/2097152:ℚ) (3903150705292,3903150705319) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw441,pw436,![pw446,pw447,pw448,pw449]⟩

private def pw450 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-15/64:ℚ) pw450.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-15/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw450 (B:=(15/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (13/64:ℚ) pw77.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((13/64:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101001010000 : Fin 3 → ℚ := ![(65371/262144:ℚ), (5514129/8388608:ℚ), (-118769/262144:ℚ)]

private def mixed_01101001010000 : ℚ := (-95/128:ℚ)

private def form_01101001010000 : CornerBilinear := cornerBilinearOf 1 shift_01101001010000 mixed_01101001010000

private theorem check_01101001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001010000) (cross:=mixed_01101001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001010000) (ps:=profiles) box_01101001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw18,pw329,pw47] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_01101001010001 : RayRectangle := box_0110100101000.half true true

private theorem check_01101001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001010001 :=
  adaptiveCornerCheck_omitted (r:=box_01101001010001) (main:=1) ![⟨(1056582897622,1056582897641),
    (4444444444440,4444444444509),
    (4279782806063,4279782806133)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(848807304047,848807304064),
    (3936112789734,3936112789804),
    (4110497302741,4110497302810)⟩,⟨(3842044763828,3842044763856),
    (7142184228789,7142184228836),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110100101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100101000 :=
  adaptiveCornerCheck_split box_0110100101000 true check_01101001010000 check_01101001010001

private def box_0110100101001 : RayRectangle := box_011010010100.half false true

private def pw451 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (7494821/33554432:ℚ) (929410208552,929410208569) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (33399643/33554432:ℚ) (9926983256876,9926983256880) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (8019109/33554432:ℚ) (1034545574346,1034545574364) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (18195291/33554432:ℚ) (3790804721194,3790804721222) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw441,pw451,![pw452,pw453,pw454,pw455]⟩

private def pw456 := cornerPower qLo qHi (7057317/33554432:ℚ) (844900601593,844900601610) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (32788571/33554432:ℚ) (9640663929738,9640663929743) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (8105893/33554432:ℚ) (1052346910961,1052346910980) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (19157083/33554432:ℚ) (4113273793434,4113273793462) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw451,pw408,![pw456,pw457,pw458,pw459]⟩

private def pw460 := cornerPower qLo qHi (1934249/8388608:ℚ) (977456695076,977456695095) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (8289367/8388608:ℚ) (9813141697319,9813141697324) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (4619351/8388608:ℚ) (3884383057531,3884383057558) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw451,pw451,![pw460,pw461,pw460,pw462]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (-15/64:ℚ) (-7/32:ℚ) pw106.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-15/64:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw77.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100101001 : Fin 3 → ℚ := ![(3863/16384:ℚ), (10993269/16777216:ℚ), (-239069/524288:ℚ)]

private def mixed_0110100101001 : ℚ := (-5977/8192:ℚ)

private def form_0110100101001 : CornerBilinear := cornerBilinearOf 1 shift_0110100101001 mixed_0110100101001

private theorem check_0110100101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100101001) (cross:=mixed_0110100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100101001) (ps:=profiles) box_0110100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt94 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw18,pw329,pw148] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_011010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010010100 :=
  adaptiveCornerCheck_split box_011010010100 false check_0110100101000 check_0110100101001

private def box_011010010101 : RayRectangle := box_01101001010.half true true

private theorem check_011010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010010101 :=
  adaptiveCornerCheck_omitted (r:=box_011010010101) (main:=1) ![⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001010 :=
  adaptiveCornerCheck_split box_01101001010 true check_011010010100 check_011010010101

private def box_01101001011 : RayRectangle := box_0110100101.half false true

private def box_011010010110 : RayRectangle := box_01101001011.half true false

private def pw463 := cornerPower qLo qHi (2057537/8388608:ℚ) (1078028957007,1078028957026) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (8166079/8388608:ℚ) (9582822977340,9582822977346) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (1795393/8388608:ℚ) (868599282361,868599282378) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (4758207/8388608:ℚ) (4071068619675,4071068619703) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw408,pw451,![pw463,pw464,pw465,pw466]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (-7/32:ℚ) (-3/16:ℚ) pw77.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-7/32:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010010110 : Fin 3 → ℚ := ![(114135/524288:ℚ), (5463451/8388608:ℚ), (-119195/262144:ℚ)]

private def mixed_011010010110 : ℚ := (-11857/16384:ℚ)

private def form_011010010110 : CornerBilinear := cornerBilinearOf 1 shift_011010010110 mixed_011010010110

private theorem check_011010010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010010110) (cross:=mixed_011010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010010110) (ps:=profiles) box_011010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt96 pt90 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw18,pw27,pw148] (by decide +kernel) (gx:=gap63Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_011010010111 : RayRectangle := box_01101001011.half true true

private def pw467 := cornerPower qLo qHi (263387/1048576:ℚ) (1119473092150,1119473092170) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (1047333/1048576:ℚ) (9981218097537,9981218097540) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (230619/1048576:ℚ) (906906490530,906906490548) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (555813/1048576:ℚ) (3656549567109,3656549567137) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw451,pw13,![pw467,pw468,pw469,pw470]⟩

private def pw471 := cornerPower qLo qHi (8933003/33554432:ℚ) (1227549405078,1227549405098) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (33010037/33554432:ℚ) (9744074949933,9744074949937) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (6835851/33554432:ℚ) (803264518767,803264518784) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (18329973/33554432:ℚ) (3835374369633,3835374369661) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw408,pw13,![pw471,pw472,pw473,pw474]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (1/4:ℚ) pw106.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010010111 : Fin 3 → ℚ := ![(111405/524288:ℚ), (10989755/16777216:ℚ), (-247369/524288:ℚ)]

private def mixed_011010010111 : ℚ := (-11467/16384:ℚ)

private def form_011010010111 : CornerBilinear := cornerBilinearOf 1 shift_011010010111 mixed_011010010111

private theorem check_011010010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010010111) (cross:=mixed_011010010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010010111) (ps:=profiles) box_011010010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw329,pw18,pw27,pw148] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_01101001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001011 :=
  adaptiveCornerCheck_split box_01101001011 true check_011010010110 check_011010010111

private theorem check_0110100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100101 :=
  adaptiveCornerCheck_split box_0110100101 false check_01101001010 check_01101001011

private theorem check_011010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010010 :=
  adaptiveCornerCheck_split box_011010010 true check_0110100100 check_0110100101

private def box_011010011 : RayRectangle := box_01101001.half false true

private def pw475 := cornerPower qLo qHi (4989091/16777216:ℚ) (1462859697665,1462859697687) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (15982429/16777216:ℚ) (9259628600078,9259628600086) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (2891939/16777216:ℚ) (616357045662,616357045677) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (9690973/16777216:ℚ) (4190059653017,4190059653044) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw475,pw476,pw477,pw478]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010011 : Fin 3 → ℚ := ![(182721/1048576:ℚ), (2546613/4194304:ℚ), (-80217/262144:ℚ)]

private def mixed_011010011 : ℚ := (-44831/65536:ℚ)

private def form_011010011 : CornerBilinear := cornerBilinearOf 1 shift_011010011 mixed_011010011

private theorem check_011010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010011) (cross:=mixed_011010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010011) (ps:=profiles) box_011010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt99 pt88 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw18,pw329,pw107] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_01101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_split box_01101001 false check_011010010 check_011010011

private theorem check_0110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def pw479 := cornerPower qLo qHi (2368857/8388608:ℚ) (1347771192770,1347771192791) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (7068327/8388608:ℚ) (7622916458049,7622916458065) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (1320281/8388608:ℚ) (533627033502,533627033515) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (6019751/8388608:ℚ) (5910019016463,5910019016487) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw61,pw26,![pw479,pw480,pw481,pw482]⟩

private def gap67Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap67 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010 : Fin 3 → ℚ := ![(123735/1048576:ℚ), (10131553/16777216:ℚ), (-732613/2097152:ℚ)]

private def mixed_01101010 : ℚ := (-25891/32768:ℚ)

private def form_01101010 : CornerBilinear := cornerBilinearOf 1 shift_01101010 mixed_01101010

private theorem check_01101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010) (cross:=mixed_01101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010) (ps:=profiles) box_01101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt20 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw83,pw329,pw59] (by decide +kernel) (gx:=gap7Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_01101011 : RayRectangle := box_0110101.half true true

private def pw483 := cornerPower qLo qHi (194953/524288:ℚ) (2084667132113,2084667132138) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (460407/524288:ℚ) (8138862971278,8138862971292) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (63881/524288:ℚ) (355655980865,355655980876) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (329335/524288:ℚ) (4785698173896,4785698173922) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw61,pw13,![pw483,pw484,pw485,pw486]⟩

private def shift_01101011 : Fin 3 → ℚ := ![(241171/1048576:ℚ), (1287919/2097152:ℚ), (-226103/524288:ℚ)]

private def mixed_01101011 : ℚ := (-27625/16384:ℚ)

private def form_01101011 : CornerBilinear := cornerBilinearOf 1 shift_01101011 mixed_01101011

private theorem check_01101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011) (cross:=mixed_01101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011) (ps:=profiles) box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw27,pw84] (by decide +kernel) (gx:=gap7Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_0110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def box_011011000 : RayRectangle := box_01101100.half false false

private theorem check_011011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_omitted (r:=box_011011000) (main:=1) ![⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011011001 : RayRectangle := box_01101100.half false true

private def box_0110110010 : RayRectangle := box_011011001.half true false

private def box_01101100100 : RayRectangle := box_0110110010.half false false

private def box_011011001000 : RayRectangle := box_01101100100.half true false

private def pw487 := cornerPower qLo qHi (4823289/16777216:ℚ) (1386559057844,1386559057865) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (16672519/16777216:ℚ) (9901272249007,9901272249010) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (3250425/16777216:ℚ) (741772674697,741772674713) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (8808199/16777216:ℚ) (3601434663961,3601434663989) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw408,pw320,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (9449497/33554432:ℚ) (1341929917123,1341929917144) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (32493543/33554432:ℚ) (9503537615108,9503537615114) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (6303769/33554432:ℚ) (706447856623,706447856638) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (18862055/33554432:ℚ) (4013325444936,4013325444963) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw351,pw13,![pw491,pw492,pw493,pw494]⟩

private def pw495 := cornerPower qLo qHi (10174207/33554432:ℚ) (1508670013063,1508670013086) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (32817409/33554432:ℚ) (9654106436814,9654106436819) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (5979903/33554432:ℚ) (649792540988,649792541003) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (18137345/33554432:ℚ) (3771688151377,3771688151405) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw351,pw320,![pw495,pw496,pw497,pw498]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw46.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw27.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011001000 : Fin 3 → ℚ := ![(48437/262144:ℚ), (10988329/16777216:ℚ), (-256097/524288:ℚ)]

private def mixed_011011001000 : ℚ := (-11135/16384:ℚ)

private def form_011011001000 : CornerBilinear := cornerBilinearOf 1 shift_011011001000 mixed_011011001000

private theorem check_011011001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011001000) (cross:=mixed_011011001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011001000) (ps:=profiles) box_011011001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw18,pw106,pw47] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_011011001001 : RayRectangle := box_01101100100.half true true

private theorem check_011011001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011001001 :=
  adaptiveCornerCheck_omitted (r:=box_011011001001) (main:=1) ![⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101100100 :=
  adaptiveCornerCheck_split box_01101100100 true check_011011001000 check_011011001001

private def box_01101100101 : RayRectangle := box_0110110010.half false true

private def pw499 := cornerPower qLo qHi (5454439/16777216:ℚ) (1684946651165,1684946651188) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (16565657/16777216:ℚ) (9800876243948,9800876243953) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (2832999/16777216:ℚ) (596566016109,596566016123) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (8701337/16777216:ℚ) (3532429068463,3532429068491) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw351,pw235,![pw499,pw500,pw501,pw502]⟩

private def pw503 := cornerPower qLo qHi (89529/262144:ℚ) (1821772901709,1821772901733) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (254535/262144:ℚ) (9543869773547,9543869773553) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (40377/262144:ℚ) (515664404970,515664404984) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (139847/262144:ℚ) (3693896361018,3693896361046) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw26,pw235,![pw503,pw504,pw505,pw506]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw27.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101100101 : Fin 3 → ℚ := ![(84199/524288:ℚ), (5482399/8388608:ℚ), (-260775/524288:ℚ)]

private def mixed_01101100101 : ℚ := (-22149/32768:ℚ)

private def form_01101100101 : CornerBilinear := cornerBilinearOf 1 shift_01101100101 mixed_01101100101

private theorem check_01101100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100101) (cross:=mixed_01101100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100101) (ps:=profiles) box_01101100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt106 pt100 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw18,pw106,pw148] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private theorem check_0110110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110110010 :=
  adaptiveCornerCheck_split box_0110110010 false check_01101100100 check_01101100101

private def box_0110110011 : RayRectangle := box_011011001.half true true

private theorem check_0110110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110110011 :=
  adaptiveCornerCheck_omitted (r:=box_0110110011) (main:=1) ![⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(3333333333331,3333333333358),
    (7142184228789,7142184228836),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_split box_011011001 true check_0110110010 check_0110110011

private theorem check_01101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=1) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private def box_01101110 : RayRectangle := box_0110111.half false false

private def box_011011100 : RayRectangle := box_01101110.half true false

private def pw507 := cornerPower qLo qHi (12978843/33554432:ℚ) (2219120663792,2219120663817) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (33158501/33554432:ℚ) (9813626260020,9813626260024) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (4590235/33554432:ℚ) (427294365789,427294365801) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (16381285/33554432:ℚ) (3209516595108,3209516595136) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw26,pw90,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (2832613/8388608:ℚ) (1789311572506,1789311572530) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (7653147/8388608:ℚ) (8646482960833,8646482960845) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1259749/8388608:ℚ) (495373260714,495373260727) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (5031707/8388608:ℚ) (4448142092643,4448142092671) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw44,pw13,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (1770445/4194304:ℚ) (2548641581758,2548641581784) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (3996723/4194304:ℚ) (9263727167935,9263727167943) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (459725/4194304:ℚ) (300731956067,300731956077) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (2161715/4194304:ℚ) (3497440759380,3497440759408) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw44,pw90,![pw515,pw516,pw517,pw518]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011100 : Fin 3 → ℚ := ![(-39925/65536:ℚ), (2356401/4194304:ℚ), (-568403/2097152:ℚ)]

private def mixed_011011100 : ℚ := (167553/131072:ℚ)

private def form_011011100 : CornerBilinear := cornerBilinearOf 1 shift_011011100 mixed_011011100

private theorem check_011011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011100) (cross:=mixed_011011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011100) (ps:=profiles) box_011011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt108 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw18,pw77,pw99] (by decide +kernel) (gx:=gap4Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_011011101 : RayRectangle := box_01101110.half true true

private theorem check_011011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011101 :=
  adaptiveCornerCheck_omitted (r:=box_011011101) (main:=1) ![⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101110 :=
  adaptiveCornerCheck_split box_01101110 true check_011011100 check_011011101

private def box_01101111 : RayRectangle := box_0110111.half false true

private def box_011011110 : RayRectangle := box_01101111.half true false

private def pw519 := cornerPower qLo qHi (15406769/33554432:ℚ) (2912204966199,2912204966226) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (30730575/33554432:ℚ) (8699361765504,8699361765515) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (2823857/33554432:ℚ) (197839228607,197839228615) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (18147663/33554432:ℚ) (3775089481833,3775089481861) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw61,pw90,![pw519,pw520,pw521,pw522]⟩

private def gap73Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap73 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011011110 : Fin 3 → ℚ := ![(47687/524288:ℚ), (5079889/8388608:ℚ), (-832625/2097152:ℚ)]

private def mixed_011011110 : ℚ := (-96669/131072:ℚ)

private def form_011011110 : CornerBilinear := cornerBilinearOf 1 shift_011011110 mixed_011011110

private theorem check_011011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011110) (cross:=mixed_011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011110) (ps:=profiles) box_011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt110 pt102 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw29,pw46,pw107] (by decide +kernel) (gx:=gap73Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_011011111 : RayRectangle := box_01101111.half true true

private def pw523 := cornerPower qLo qHi (17393351/33554432:ℚ) (3529430153981,3529430154009) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (32938297/33554432:ℚ) (9710532194061,9710532194066) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (2713287/33554432:ℚ) (185702657593,185702657601) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (14063929/33554432:ℚ) (2520284959073,2520284959099) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw523,pw524,pw525,pw526]⟩

private def pw527 := cornerPower qLo qHi (9365623/16777216:ℚ) (3969301461499,3969301461526) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (15800201/16777216:ℚ) (9092853244512,9092853244521) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (977015/16777216:ℚ) (110371951538,110371951545) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (7411593/16777216:ℚ) (2739315762470,2739315762497) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw61,pw3,![pw527,pw528,pw529,pw530]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw28.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011111 : Fin 3 → ℚ := ![(89425/1048576:ℚ), (5671939/8388608:ℚ), (-1227325/2097152:ℚ)]

private def mixed_011011111 : ℚ := (-47343/65536:ℚ)

private def form_011011111 : CornerBilinear := cornerBilinearOf 1 shift_011011111 mixed_011011111

private theorem check_011011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011111) (cross:=mixed_011011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011111) (ps:=profiles) box_011011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt112 pt111 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw18,pw45,pw47] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private theorem check_01101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101111 :=
  adaptiveCornerCheck_split box_01101111 true check_011011110 check_011011111

private theorem check_0110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_split box_0110111 false check_01101110 check_01101111

private theorem check_011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_omitted (r:=box_01110) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def pw531 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw531,pw531,pw531,pw532]⟩

private def pw533 := cornerPower qLo qHi (26103771/33554432:ℚ) (6716842480799,6716842480820) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (7450661/33554432:ℚ) (920745687855,920745687873) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (41005093/33554432:ℚ) (13741402825014,13741402825046) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw533,pw534,pw534,pw535]⟩

private def gap75Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap75 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap76Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap76 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw536 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_10 : Fin 3 → ℚ := ![(-670223/4194304:ℚ), (10131553/16777216:ℚ), (-662669/16777216:ℚ)]

private def mixed_10 : ℚ := (-8637881/16777216:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 1 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt20 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw59,pw15,pw536] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def pw537 := cornerPower qLo qHi (2755477/8388608:ℚ) (1712701000246,1712701000269) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (5633131/8388608:ℚ) (5319814722286,5319814722312) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (658325/8388608:ℚ) (177100955945,177100955953) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (7730283/8388608:ℚ) (8785015612452,8785015612463) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw13,pw61,![pw537,pw538,pw539,pw540]⟩

private def pw541 := cornerPower qLo qHi (18062553/33554432:ℚ) (3747066805559,3747066805586) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (23880487/33554432:ℚ) (5832978823787,5832978823811) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (1285337/33554432:ℚ) (56823961602,56823961607) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw541,pw542,pw543,pw542]⟩

private def gap77Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap77 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000 : Fin 3 → ℚ := ![(-181941/4194304:ℚ), (10131553/16777216:ℚ), (-1637025/4194304:ℚ)]

private def mixed_110000 : ℚ := (-302329/262144:ℚ)

private def form_110000 : CornerBilinear := cornerBilinearOf 1 shift_110000 mixed_110000

private theorem check_110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000) (cross:=mixed_110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000) (ps:=profiles) box_110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt102 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw83,pw106,pw425] (by decide +kernel) (gx:=gap77Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_110001 : RayRectangle := box_11000.half true true

private def pt118 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw31,pw31,pw61,pw3]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110001 : Fin 3 → ℚ := ![(-16945/131072:ℚ), (5277239/8388608:ℚ), (-1029975/2097152:ℚ)]

private def mixed_110001 : ℚ := (-849017/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 1 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt113 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw29,pw45,pw84] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def pw544 := cornerPower qLo qHi (16847133/33554432:ℚ) (3355377280031,3355377280059) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (16707299/33554432:ℚ) (3311343059141,3311343059169) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (69917/33554432:ℚ) (562925182,562925185) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (33484515/33554432:ℚ) (9966994444104,9966994444107) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw3,pw61,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (30903005/33554432:ℚ) (8776854345163,8776854345174) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (19428643/33554432:ℚ) (4206071322853,4206071322880) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (2651427/33554432:ℚ) (179037102287,179037102295) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw548,pw549,pw550,pw549]⟩

private def gap79Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap79 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11001 : Fin 3 → ℚ := ![(-1630921/4194304:ℚ), (11580533/16777216:ℚ), (-730419/1048576:ℚ)]

private def mixed_11001 : ℚ := (22011/524288:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 1 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw425,pw121,pw58,pw18] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw551 := cornerPower qLo qHi (1216661/1048576:ℚ) (12657283613738,12657283613761) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (356203/1048576:ℚ) (1806372753392,1806372753416) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (880491/1048576:ℚ) (7581252872092,7581252872110) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw551,pw552,pw552,pw553]⟩

private def pw554 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw555 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(-434015/4194304:ℚ), (9186721/16777216:ℚ), (-6893755/8388608:ℚ)]

private def mixed_1101 : ℚ := (1226491/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt120 pt115 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw554,pw148,pw209,pw555] (by decide +kernel) (gx:=gap10Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_omitted (r:=box_1110000) (main:=1) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_omitted (r:=box_1110001) (main:=1) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw556 := cornerPower qLo qHi (5487681/8388608:ℚ) (5103754300208,5103754300234) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (7095231/8388608:ℚ) (7668955188030,7668955188047) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (244801/8388608:ℚ) (36921383564,36921383569) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (3949503/8388608:ℚ) (3030285557888,3030285557915) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw556,pw557,pw558,pw559]⟩

private def pw560 := cornerPower qLo qHi (36896563/33554432:ℚ) (11624052072749,11624052072764) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (30212301/33554432:ℚ) (8467972871635,8467972871648) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (852173/33554432:ℚ) (29623253630,29623253635) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw560,pw561,pw562,pw562]⟩

private def pw563 := cornerPower qLo qHi (39592021/33554432:ℚ) (12998459518618,12998459518644) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (27516843/33554432:ℚ) (7302195277937,7302195277956) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (2351019/33554432:ℚ) (147968984983,147968984990) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw563,pw564,pw565,pw565]⟩

private def shift_111001 : Fin 3 → ℚ := ![(-818795/1048576:ℚ), (13507073/16777216:ℚ), (-7076873/8388608:ℚ)]

private def mixed_111001 : ℚ := (259821/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt123 pt118 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw554,pw83,pw58,pw14] (by decide +kernel) (gx:=gap66Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def pw566 := cornerPower qLo qHi (44129815/33554432:ℚ) (15437691195395,15437691195443) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (22979049/33554432:ℚ) (5487870929506,5487870929531) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (6201833/33554432:ℚ) (688427522426,688427522441) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw566,pw567,pw568,pw568]⟩

private def shift_11101 : Fin 3 → ℚ := ![(-342783/524288:ℚ), (12974157/16777216:ℚ), (-452311/524288:ℚ)]

private def mixed_11101 : ℚ := (1199387/2097152:ℚ)

private def form_11101 : CornerBilinear := cornerBilinearOf 1 shift_11101 mixed_11101

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101) (cross:=mixed_11101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101) (ps:=profiles) box_11101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt124 pt120 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw78,pw77,pw148] (by decide +kernel) (gx:=gap78Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pw569 := cornerPower qLo qHi (51394343/33554432:ℚ) (19655326312692,19655326312785) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (15714521/33554432:ℚ) (3004942007543,3004942007570) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw569,pw570,pw570,pw570]⟩

private def pw571 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(-203579/4194304:ℚ), (7896787/16777216:ℚ), (-5603821/8388608:ℚ)]

private def mixed_1111 : ℚ := (765619/4194304:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 1 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt125 pt121 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw571,pw15,pw147,pw78] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]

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


end HlawkaExplicitZeroBox101Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox101Ray1.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

