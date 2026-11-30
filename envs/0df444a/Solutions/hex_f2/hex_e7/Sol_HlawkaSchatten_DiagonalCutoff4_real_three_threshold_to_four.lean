-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_threshold_to_four
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:28:58.253581+00:00
-- url     : https://prove2.me/submissions/48ed3075-5138-4893-a0a7-846b3ab2e180
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ff.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_398_to_four
import Theorems.hex_c1.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_375_to_398
import Theorems.hex_05.hex_8d.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_light_through_375
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Module

open scoped BigOperators NNReal Topology
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/- Generic coordinate norm and cyclic facts adapted from accepted proofs by
Ezzeri Esa, bwdaugherty and Yuxuan Xu (Apache-2.0). -/

namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _


@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]


/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]


end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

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

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)

theorem half_weight_budget {q : ℝ} (hq : 1 ≤ q) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1) (hhalf : w 0=1/2) :
    ScalarBudget q w 1 := by
  let α : Fin 3 → ℝ := ![w 2+w 3,w 1+w 3,w 1+w 2]
  have hs : w 1+w 2+w 3=1/2 := by
    rw [Fin.sum_univ_four,hhalf] at hsum
    linarith only [hsum]
  refine ⟨α,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [α] <;> exact add_nonneg (hw _) (hw _)
  · rw [Fin.sum_univ_three]
    change (w 2+w 3)+(w 1+w 3)+(w 1+w 2) ≤ 1
    linarith only [hs]
  · intro x
    obtain ⟨t,ht⟩ := half_weight_scalar_budget (a := x 0) (b := x 1) (c := x 2)
      hq (hw 1) (hw 2) (hw 3) hs
    refine ⟨t,?_⟩
    simpa [signCenters,α,Fin.sum_univ_four,Fin.sum_univ_three,hhalf,
      Matrix.vecHead,Matrix.vecTail,add_assoc] using ht

/-- A scalar budget controls the weighted average radius in every finite dimension. -/
theorem vector_power_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*(lpNorm q (fun j => (signCenters a b c i j-h j)/2))^q) ≤ k := by
  classical
  obtain ⟨α,hα,hαsum,hscalar⟩ := hbudget
  let x (i : ι) : Fin 3 → ℝ := fun j => ![a,b,c] j i
  choose h hh using fun i : ι => hscalar (x i)
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hcoord (j : ι) : (∑ i, w i*moment q (v i j)) ≤ ∑ i, α i*moment q (x j i) := by
    have he (i : Fin 4) : signCenters a b c i j = signCenters (x j 0) (x j 1) (x j 2) i := by
      fin_cases i <;> rfl
    simp_rw [v,he]
    exact hh j
  have hmass (i : Fin 4) : lpNorm q (v i)^q = ∑ j, moment q (v i j) := by
    simpa only [moment,Real.norm_eq_abs] using lpNorm_rpow (by positivity : 0 < q) (v i)
  have hpower : (∑ i, w i*lpNorm q (v i)^q) ≤ k := by
    simp_rw [hmass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hcoord j).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, α j*1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hn j) (hα j)
      _ ≤ k := by simpa only [mul_one] using hαsum
  exact ⟨h,hpower⟩

theorem vector_weighted_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*lpNorm q (fun j => (signCenters a b c i j-h j)/2)) ≤ k^(1/q) := by
  obtain ⟨h,hpower⟩ := vector_power_budget hq hw hsum hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hmean := Real.arith_mean_le_rpow_mean Finset.univ w (fun i => lpNorm q (v i))
    (fun i _ => hw i) hsum (fun i _ => lpNorm_nonneg q (v i)) hq
  have hpos : 0 ≤ ∑ i, w i*lpNorm q (v i)^q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (lpNorm_nonneg q _) _)
  exact ⟨h,hmean.trans (Real.rpow_le_rpow hpos hpower (by positivity))⟩

theorem pair_support_identity {ι : Type*} [Fintype ι]
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0) (a b c h : ι → ℝ) :
    (∑ i, ∑ j, ((signCenters a b c i j-h j)/2)*f i j) =
      ∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j)) := by
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have he (j : ι) :
      (∑ i : Fin 4, v i j*f i j)=
        a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j) := by
    rw [Fin.sum_univ_four]
    change ((a j+b j+c j-h j)/2)*f 0 j+((a j-b j-c j-h j)/2)*f 1 j+
      ((-a j+b j-c j-h j)/2)*f 2 j+((-a j-b j+c j-h j)/2)*f 3 j = _
    linear_combination (-(a j+b j+c j+h j)/2)*(hz j)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => he j

theorem pair_support_from_scalar_budget {ι : Type*} [Fintype ι] {p q k : ℝ}
    (hpq : p.HolderConjugate q) (f : Fin 4 → ι → ℝ)
    (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (w : Fin 4 → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hw : ∀ i, 0 ≤ w i) (hsw : ∑ i, w i=1)
    (hweights : ∀ i, lpNorm p (f i)=S*w i)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    (∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j))) ≤ S*k^(1/q) := by
  obtain ⟨h,hh⟩ := vector_weighted_budget hpq.symm.lt.le hw hsw hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  rw [← pair_support_identity f hz a b c h]
  calc
    _ ≤ ∑ i, lpNorm p (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hpq.symm
      simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
    _ = S*(∑ i, w i*lpNorm q (v i)) := by
      simp_rw [hweights,mul_assoc,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hS


end HlawkaSchatten.Threshold

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

private theorem moment_mul {q r x : ℝ} (hr : 0 ≤ r) :
    moment q (r*x) = r^q*moment q x := by
  unfold moment
  rw [abs_mul, abs_of_nonneg hr, Real.mul_rpow hr (abs_nonneg x)]

private theorem balanced_pair_endpoint {q A B t a b : ℝ} (hq : 1 ≤ q)
    (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1)) :
    A*moment q (t*a)+B*moment q (a+b-t*a) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  have hd : 0 < 2-t := by linarith only [ht₁]
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht₁
  let u := (1-t)/(2-t)
  let v := 1/(2-t)
  have hs : u+v=1 := by
    dsimp [u,v]
    field_simp [hd.ne']
    ring
  have hJ := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (div_nonneg hn hd.le) (one_div_nonneg.mpr hd.le) hs
  simp only [smul_eq_mul] at hJ
  have he : (2-t)*(u*a+v*b)=a+b-t*a := by
    dsimp [u,v]
    field_simp [hd.ne']
    ring
  have hT : t^q = t^(q-1)*t := by
    have hh := Real.rpow_add ht (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hD : (2-t)^q = (2-t)^(q-1)*(2-t) := by
    have h := Real.rpow_add hd (q-1) 1
    rw [sub_add_cancel,Real.rpow_one] at h
    exact h
  rw [moment_mul ht.le,← he,moment_mul hd.le]
  have hJ' := mul_le_mul_of_nonneg_left hJ (mul_nonneg hB
    (Real.rpow_nonneg hd.le q))
  calc
    _ ≤ A*t^q*moment q a+B*(2-t)^q*(u*moment q a+v*moment q b) := by
      linarith only [hJ']
    _ = _ := by
      rw [hT,hD,show A*(t^(q-1)*t)=(A*t^(q-1))*t by ring,hbalance]
      dsimp only [u,v]
      field_simp [hd.ne']
      ring

private theorem balanced_pair_between {q A B t a b m : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1))
    (ha : a ≤ m) (hb : m ≤ b) :
    A*moment q (t*m)+B*moment q (a+b-t*m) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  have h0 := balanced_pair_endpoint (a:=a) (b:=b) hq hB ht ht₁ hbalance
  have h1 := balanced_pair_endpoint (a:=b) (b:=a) hq hB ht ht₁ hbalance
  rw [add_comm b a,add_comm (moment q b) (moment q a)] at h1
  by_cases he : a=b
  · have hm : m=a := le_antisymm (he ▸ hb) ha
    rwa [hm]
  have hba : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let v := (m-a)/(b-a)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) hba.le
  have hv1 : v ≤ 1 := (div_le_iff₀ hba).mpr (by linarith only [hb])
  have hu : 0 ≤ 1-v := sub_nonneg.mpr hv1
  have hv_eq : v*(b-a)=m-a := by dsimp [v]; field_simp
  have hm : (1-v)*a+v*b=m := by linarith only [hv_eq]
  have h01 : (1-v)* (t*a)+v*(t*b)=t*m := by
    rw [← hm]
    ring
  have h02 : (1-v)*(a+b-t*a)+v*(a+b-t*b)=a+b-t*m := by
    rw [← hm]
    ring
  have hsum : 1-v+v=1 := by ring
  have hC := (moment_convex hq).2 (mem_univ (t*a)) (mem_univ (t*b)) hu hv hsum
  have hD := (moment_convex hq).2 (mem_univ (a+b-t*a)) (mem_univ (a+b-t*b)) hu hv hsum
  simp only [smul_eq_mul,h01] at hC
  simp only [smul_eq_mul,h02] at hD
  have hC' := mul_le_mul_of_nonneg_left hC hA
  have hD' := mul_le_mul_of_nonneg_left hD hB
  have h0' := mul_le_mul_of_nonneg_left h0 hu
  have h1' := mul_le_mul_of_nonneg_left h1 hv
  nlinarith only [hC',hD',h0',h1',
    congrArg (fun z : ℝ => z*(B*(2-t)^(q-1)*(moment q a+moment q b))) hsum]

private theorem balanced_sorted_pair {q A B t a b m : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1))
    (hlo : min a b ≤ m) (hhi : m ≤ max a b) :
    A*moment q (t*m)+B*moment q (a+b-t*m) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  rcases le_total a b with h | h
  · exact balanced_pair_between hq hA hB ht ht₁ hbalance
      (by rwa [min_eq_left h] at hlo) (by rwa [max_eq_right h] at hhi)
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    have h' := balanced_pair_between (a:=b) (b:=a) (m:=m) hq hA hB ht ht₁ hbalance hlo hhi
    rwa [add_comm b a,add_comm (moment q b) (moment q a)] at h'

theorem balanced_median_budget {q t : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i=1) (hB : 0 < 1-w 0) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : w 0*t^(q-1)=(1-w 0)*(2-t)^(q-1)) :
    ScalarBudget q w (2*(1-w 0)*(2-t)^(q-1)) := by
  let B := 1-w 0
  let C := (2-t)^(q-1)
  let α : Fin 3 → ℝ := ![C*(w 2+w 3),C*(w 1+w 3),C*(w 1+w 2)]
  have hC : 0 ≤ C := by
    exact Real.rpow_nonneg (by linarith only [ht₁]) _
  have hs : w 1+w 2+w 3=B := by
    rw [Fin.sum_univ_four] at hsum
    dsimp only [B]
    linarith only [hsum]
  refine ⟨α,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [α] <;> exact mul_nonneg hC (add_nonneg (hw _) (hw _))
  · rw [Fin.sum_univ_three]
    change C*(w 2+w 3)+C*(w 1+w 3)+C*(w 1+w 2) ≤ 2*B*C
    nlinarith only [congrArg (fun z : ℝ => C*z) hs]
  · intro x
    obtain ⟨m,hab,hac,hbc⟩ := median_exists (x 0) (x 1) (x 2)
    let a := x 0
    let b := x 1
    let c := x 2
    refine ⟨a+b+c-2*t*m,?_⟩
    rw [Fin.sum_univ_three,Fin.sum_univ_four]
    change w 0*moment q ((a+b+c-(a+b+c-2*t*m))/2) +
      w 1*moment q ((a-b-c-(a+b+c-2*t*m))/2) +
      w 2*moment q ((-a+b-c-(a+b+c-2*t*m))/2) +
      w 3*moment q ((-a-b+c-(a+b+c-2*t*m))/2) ≤
        C*(w 2+w 3)*moment q a+C*(w 1+w 3)*moment q b+C*(w 1+w 2)*moment q c
    rw [show (a+b+c-(a+b+c-2*t*m))/2 = t*m by ring,
      show (a-b-c-(a+b+c-2*t*m))/2 = -(b+c-t*m) by ring,
      show (-a+b-c-(a+b+c-2*t*m))/2 = -(a+c-t*m) by ring,
      show (-a-b+c-(a+b+c-2*t*m))/2 = -(a+b-t*m) by ring]
    simp only [moment_even]
    have h1 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hbc.1 hbc.2
    have h2 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hac.1 hac.2
    have h3 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hab.1 hab.2
    have m1 := mul_le_mul_of_nonneg_left h1 (hw 1)
    have m2 := mul_le_mul_of_nonneg_left h2 (hw 2)
    have m3 := mul_le_mul_of_nonneg_left h3 (hw 3)
    refine le_of_mul_le_mul_left ?_ hB
    linear_combination (norm := dsimp [a,b,c,C,B] <;> ring <;> norm_num) m1+m2+m3+
      (- w 0*moment q (t*m)) * hs

private theorem rpow_balance_exists {q A B : ℝ} (hq : 1 < q)
    (hB : 0 < B) (hBA : B ≤ A) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ A*t^(q-1)=B*(2-t)^(q-1) := by
  let r := q-1
  have hr : 0 < r := by dsimp [r]; linarith only [hq]
  have hA : 0 < A := hB.trans_le hBA
  let a := A^(1/r)
  let b := B^(1/r)
  have ha : 0 < a := Real.rpow_pos_of_pos hA _
  have hb : 0 < b := Real.rpow_pos_of_pos hB _
  have hba : b ≤ a := Real.rpow_le_rpow hB.le hBA (by positivity)
  let z := 2/(a+b)
  have hz : 0 < z := by dsimp [z]; positivity
  let t := z*b
  have ht : 0 < t := mul_pos hz hb
  have ht₁ : t ≤ 1 := by
    dsimp [t,z]
    rw [div_mul_eq_mul_div]
    apply (div_le_one (show 0 < a+b by positivity)).2
    linarith only [hba]
  have hrest : 2-t=z*a := by
    dsimp [t,z]
    field_simp [show a+b ≠ 0 by positivity]
    ring
  have ha' : a^r=A := by
    dsimp only [a]
    rw [← Real.rpow_mul hA.le,one_div_mul_cancel hr.ne',Real.rpow_one]
  have hb' : b^r=B := by
    dsimp only [b]
    rw [← Real.rpow_mul hB.le,one_div_mul_cancel hr.ne',Real.rpow_one]
  refine ⟨t,ht,ht₁,?_⟩
  change A*t^r=B*(2-t)^r
  rw [hrest,show t=z*b by rfl,Real.mul_rpow hz.le hb.le,Real.mul_rpow hz.le ha.le,ha',hb']
  ring

private theorem rpow_balance_test {q A B t s : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B)
    (ht : 0 < t) (ht' : 0 < 2-t) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1)) :
    2*B*(2-t)^(q-1) ≤ A*s^q+B*(2-s)^q := by
  let u := t/2
  let v := (2-t)/2
  have hU : 0 ≤ s/t := div_nonneg hs ht.le
  have hV : 0 ≤ (2-s)/(2-t) := div_nonneg (sub_nonneg.mpr hs') ht'.le
  have hsum : u+v=1 := by dsimp [u,v]; ring
  have hj := (convexOn_rpow hq).2 hU hV (by dsimp [u]; positivity)
    (div_nonneg ht'.le (by norm_num)) hsum
  have he : u*(s/t)+v*((2-s)/(2-t))=1 := by dsimp [u,v]; field_simp [ht.ne',ht'.ne']; ring
  simp only [smul_eq_mul] at hj
  dsimp only [v] at he
  rw [he,Real.one_rpow] at hj
  have hT : t^q=t^(q-1)*t := by
    have hh := Real.rpow_add ht (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hD : (2-t)^q=(2-t)^(q-1)*(2-t) := by
    have hh := Real.rpow_add ht' (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hA0 : 0 < t^(q-1) := Real.rpow_pos_of_pos ht _
  have hB0 : 0 < (2-t)^(q-1) := Real.rpow_pos_of_pos ht' _
  have hF := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*B*(2-t)^(q-1) by positivity)
  rw [Real.div_rpow hs ht.le,Real.div_rpow (sub_nonneg.mpr hs') ht'.le,hT,hD] at hF
  calc
    _ ≤ 2*B*(2-t)^(q-1)*(u*(s^q/(t^(q-1)*t))+
      v*((2-s)^q/((2-t)^(q-1)*(2-t)))) := by simpa only [mul_one] using hF
    _ = _ := by
      have hsimp : 2*(A*t^(q-1))*(u*(s^q/(t^(q-1)*t)))=A*s^q := by
        dsimp [u]
        field_simp [hA0.ne',ht.ne']
      rw [mul_add]
      have hleft : 2*B*(2-t)^(q-1)*(u*(s^q/(t^(q-1)*t)))= A*s^q := by
        rw [show 2*B*(2-t)^(q-1)=2*(A*t^(q-1)) by simpa only [mul_assoc] using congrArg (fun x : ℝ => 2*x) hbalance.symm]
        exact hsimp
      have hright : 2*B*(2-t)^(q-1)*(v*((2-s)^q/((2-t)^(q-1)*(2-t))))=B*(2-s)^q := by
        dsimp [v]
        field_simp [hB0.ne',ht'.ne']
      rw [hleft,hright]

theorem ScalarBudget.mono {q k l : ℝ} {w : Fin 4 → ℝ} (h : ScalarBudget q w k) (hkl : k ≤ l) :
    ScalarBudget q w l := by
  obtain ⟨a,ha,hbound,hall⟩ := h
  exact ⟨a,ha,hbound.trans hkl,hall⟩

/-- With one weight at least one half, the scalar budget is at most the moment of its binary test. -/
theorem heavy_weight_budget {q s : ℝ} (hq : 1 < q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hh : 1/2 ≤ w 0) (hne : w 0 < 1) (hs : 0 ≤ s) (htwo : s ≤ 2) :
    ScalarBudget q w (w 0*s^q+(1-w 0)*(2-s)^q) := by
  have hB : 0 < 1-w 0 := sub_pos.mpr hne
  obtain ⟨t,ht,ht₁,htb⟩ := rpow_balance_exists hq hB (by linarith only [hh])
  apply (balanced_median_budget hq.le hw hsum hB ht ht₁ htb).mono
  exact rpow_balance_test hq.le hB.le ht (by linarith only [ht₁]) hs htwo htb



end HlawkaSchatten.Threshold

open scoped BigOperators NNReal

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

noncomputable def sharpWeightFactor (K : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 1 else 2*K-1

noncomputable def weightedRows {ι : Type*} [Fintype ι] (p K : ℝ) (f : Fin 4 → ι → ℝ) : ℝ :=
  ∑ i, sharpWeightFactor K i*lpNorm p (f i)

noncomputable def weightedFrequency {ι : Type*} [Fintype ι] (p K : ℝ)
    (f : Fin 4 → ι → ℝ) (i : Fin 4) : ℝ :=
  sharpWeightFactor K i*lpNorm p (f i)/weightedRows p K f

noncomputable def weightedScale (K : ℝ) (i : Fin 4) : ℝ :=
  K/sharpWeightFactor K i

noncomputable def weightedMass {ι : Type*} [Fintype ι] (p q K : ℝ) (f : Fin 4 → ι → ℝ) : ℝ :=
  ∑ i, weightedFrequency p K f i*weightedScale K i^q

noncomputable def transformedWeights {ι : Type*} [Fintype ι] (p q K : ℝ)
    (f : Fin 4 → ι → ℝ) (i : Fin 4) : ℝ :=
  weightedFrequency p K f i*weightedScale K i^q/weightedMass p q K f

private theorem factor_pos {K : ℝ} (hK : 1 ≤ K) (i : Fin 4) : 0 < sharpWeightFactor K i := by
  unfold sharpWeightFactor
  split <;> linarith only [hK]

private theorem opt_weights_positive_mass {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    0 < weightedMass p q K f := by
  have hnonneg (i : Fin 4) : 0 ≤ weightedFrequency p K f i :=
    div_nonneg (mul_nonneg (factor_pos hK i).le (lpNorm_nonneg p _)) hS.le
  have hsum : ∑ i, weightedFrequency p K f i = 1 := by
    unfold weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hsome : ∃ i, 0 < weightedFrequency p K f i := by
    by_contra! hc
    have h := Finset.sum_nonpos (s:=Finset.univ) fun i _ => hc i
    rw [hsum] at h
    norm_num at h
  obtain ⟨i,hi⟩ := hsome
  have hscale (i : Fin 4) : 0 < weightedScale K i :=
    div_pos (by linarith only [hK]) (factor_pos hK i)
  unfold weightedMass
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hnonneg j) (Real.rpow_nonneg (hscale j).le _))
    ⟨i,Finset.mem_univ _,mul_pos hi (Real.rpow_pos_of_pos (hscale i) _)⟩

theorem transformedWeights_probability {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    (∀ i, 0 ≤ transformedWeights p q K f i) ∧ (∑ i, transformedWeights p q K f i)=1 := by
  have hZ : 0 < weightedMass p q K f := opt_weights_positive_mass hK f hS
  constructor
  · intro i
    have hfac := factor_pos hK i
    have hK0 : 0 < K := by linarith only [hK]
    have hN := lpNorm_nonneg p (f i)
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hfac.le hN) hS.le)
      (Real.rpow_nonneg (div_nonneg hK0.le hfac.le) q)) hZ.le
  · unfold transformedWeights
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

theorem transformed_budget_cap {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    1/weightedMass p q K f =
      transformedWeights p q K f 0*(1/K)^q +
      (1-transformedWeights p q K f 0)*(2-1/K)^q := by
  let Z := weightedMass p q K f
  let freq (i : Fin 4) := weightedFrequency p K f i
  let s (i : Fin 4) := weightedScale K i
  let w (i : Fin 4) := transformedWeights p q K f i
  have hZ : 0 < Z := opt_weights_positive_mass hK f hS
  have hpos : 0 < K := by linarith only [hK]
  have hscale (i : Fin 4) : 0 < s i := div_pos hpos (factor_pos hK i)
  have hs : ∑ i, freq i=1 := by
    unfold freq weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hW := (transformedWeights_probability (q:=q) hK f hS).2
  change (∑ i, w i)=1 at hW
  have hitem (i : Fin 4) : w i*(1/s i)^q = freq i/Z := by
    change freq i*(s i)^q/Z*(1/s i)^q = freq i/Z
    rw [Real.div_rpow (by norm_num) (hscale i).le,Real.one_rpow]
    field_simp [hZ.ne',(Real.rpow_pos_of_pos (hscale i) q).ne']
  have hcenter : 1/s 0=1/K := by simp [s,weightedScale,sharpWeightFactor]
  have hother (i : Fin 4) (hi : i≠0) : 1/s i=2-1/K := by
    simp only [s,weightedScale,sharpWeightFactor,if_neg hi]
    field_simp [hpos.ne', (factor_pos hK i).ne'] <;> ring
  have hh : (∑ i, w i*(1/s i)^q)=1/Z := by
    simp_rw [hitem]
    rw [← Finset.sum_div,hs]
  rw [Fin.sum_univ_four] at hh hW
  rw [hcenter,hother 1 (by decide),hother 2 (by decide),hother 3 (by decide)] at hh
  change _ = w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
  linarith only [hh,congrArg (fun z : ℝ => z*(2-1/K)^q) hW]

private theorem norming_direction_exists {ι : Type*} [Fintype ι]
    {p q : ℝ} (hpq : p.HolderConjugate q) (x : ι → ℝ) :
    ∃ a : ι → ℝ, (∑ j, moment q (a j)) ≤ 1 ∧
      (∑ j, a j*x j)=lpNorm p x := by
  let v (i : ι) : ℝ≥0 := ⟨|x i|,abs_nonneg _⟩
  obtain ⟨g,hg,hG⟩ := (NNReal.isGreatest_Lp Finset.univ v hpq).1
  let a (i : ι) : ℝ := if 0 ≤ x i then (g i : ℝ) else -(g i : ℝ)
  have habs (i : ι) : |a i|=(g i : ℝ) := by
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
  have hmul (i : ι) : a i*x i=(v i : ℝ)*(g i : ℝ) := by
    change a i*x i= |x i| * (g i : ℝ)
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg h,mul_comm]
    · have hh := lt_of_not_ge h
      simp [a,h,abs_of_neg hh,mul_comm]
  refine ⟨a,?_,?_⟩
  · unfold moment
    simp_rw [habs]
    exact_mod_cast hg
  · simp_rw [hmul]
    have hG' := congrArg (fun t : ℝ≥0 => (t : ℝ)) hG
    simp only [NNReal.coe_rpow,NNReal.coe_sum,NNReal.coe_mul] at hG'
    have hv (i : ι) : (v i : ℝ)=|x i| := rfl
    simp_rw [hv] at hG' ⊢
    simpa only [lpNorm,Real.norm_eq_abs] using hG'

/-- A scalar budget at the transformed weights certifies the weighted sum of the three pair norms. -/
theorem sharp_pairs_of_transformed_budget {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hpq : p.HolderConjugate q) (hK : 1 ≤ K)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (hS : 0 < weightedRows p K f)
    (hb : ScalarBudget q (transformedWeights p q K f) (1/weightedMass p q K f)) :
    K*(lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)) ≤ weightedRows p K f := by
  classical
  have hK0 : 0 < K := by linarith only [hK]
  let S := weightedRows p K f
  let Z := weightedMass p q K f
  let freq (i : Fin 4) := weightedFrequency p K f i
  let s (i : Fin 4) := weightedScale K i
  let w (i : Fin 4) := transformedWeights p q K f i
  have hZ : 0 < Z := opt_weights_positive_mass hK f hS
  have hfreq (i : Fin 4) : 0 ≤ freq i :=
    div_nonneg (mul_nonneg (factor_pos hK i).le (lpNorm_nonneg p _)) hS.le
  have hfreq_sum : (∑ i, freq i)=1 := by
    unfold freq weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hscale (i : Fin 4) : 0 < s i := div_pos hK0 (factor_pos hK i)
  have hw := transformedWeights_probability (q:=q) hK f hS
  obtain ⟨a,ha,ha'⟩ := norming_direction_exists hpq (f 0+f 1)
  obtain ⟨b,hb',hb''⟩ := norming_direction_exists hpq (f 0+f 2)
  obtain ⟨c,hc,hc'⟩ := norming_direction_exists hpq (f 0+f 3)
  have hn (j : Fin 3) : (∑ i, moment q (![a,b,c] j i))≤1 := by
    fin_cases j
    · exact ha
    · exact hb'
    · exact hc
  obtain ⟨h,hh⟩ := vector_power_budget hpq.symm.lt.le hw.1 hw.2 hb a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  let d (i : Fin 4) := s i*lpNorm q (v i)
  have hd (i : Fin 4) : 0 ≤ d i := mul_nonneg (hscale i).le (lpNorm_nonneg q _)
  have hPower : (∑ i, freq i*(d i)^q)≤1 := by
    change (∑ i, w i*(lpNorm q (v i))^q)≤1/Z at hh
    have hterm (i : Fin 4) : Z*(w i*(lpNorm q (v i))^q)=freq i*(d i)^q := by
      dsimp only [d]
      rw [Real.mul_rpow (hscale i).le (lpNorm_nonneg q _)]
      change Z*(freq i*(s i)^q/Z*(lpNorm q (v i))^q)=_
      field_simp [hZ.ne']
    simp_rw [← hterm]
    rw [← Finset.mul_sum]
    calc
      _ ≤ Z*(1/Z) := mul_le_mul_of_nonneg_left hh hZ.le
      _ = 1 := by field_simp [hZ.ne']
  have hm := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ freq d
    (fun i _ => hfreq i) hfreq_sum (fun i _ => hd i) hpq.symm.lt.le
  have hfinal := (Real.rpow_le_rpow_iff (Finset.sum_nonneg fun i _ => mul_nonneg (hfreq i) (hd i))
    (by norm_num : (0:ℝ) ≤ 1) hpq.symm.pos).mp (by simpa only [Real.one_rpow] using hm.trans hPower)
  have hterm (i : Fin 4) : K*lpNorm p (f i)*lpNorm q (v i)=S*(freq i*d i) := by
    dsimp only [freq,weightedFrequency,d,s,weightedScale]
    field_simp [hS.ne',(factor_pos hK i).ne'] <;> rfl
  have hPair := pair_support_identity f hz a b c h
  change (∑ i, ∑ j, v i j*f i j) =
      (∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j))) at hPair
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hPair
  change (∑ i, ∑ j, v i j*f i j) = (∑ j, a j*(f 0+f 1) j)+(∑ j, b j*(f 0+f 2) j)+
    (∑ j, c j*(f 0+f 3) j) at hPair
  rw [ha',hb'',hc'] at hPair
  rw [← hPair, Finset.mul_sum]
  calc
    _ ≤ ∑ i, K*lpNorm p (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hpq.symm
      have H' : (∑ j, v i j*f i j)≤lpNorm p (f i)*lpNorm q (v i) := by
        simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
      exact (mul_le_mul_of_nonneg_left H' hK0.le).trans_eq (mul_assoc _ _ _).symm
    _ ≤ S := by
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfinal hS.le


end HlawkaSchatten.Threshold

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.Threshold

private theorem frequency_power_factor {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) (i : Fin 4) :
    weightedFrequency p K f i*weightedScale K i^q =
      (K^q/weightedRows p K f)*(lpNorm p (f i)*(sharpWeightFactor K i)^(1-q)) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hf := factor_pos hK i
  unfold weightedFrequency weightedScale
  rw [Real.div_rpow hK0 hf.le,Real.rpow_sub hf 1 q,Real.rpow_one]
  field_simp [hS.ne',(Real.rpow_pos_of_pos hf q).ne'] <;> ring

private theorem largest_transformed_weight {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f)
    (hrest : 0 < lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) :
    transformedWeights p q K f 0 =
      lpNorm p (f 0)/(lpNorm p (f 0)+(2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))) := by
  let R := K^q/weightedRows p K f
  let A := (2*K-1)^(1-q)
  let B := lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)
  have hR : 0 < R := div_pos (Real.rpow_pos_of_pos (by linarith only [hK]) _) hS
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith only [hK]) _
  have hZ : weightedMass p q K f = R*(lpNorm p (f 0)+A*B) := by
    unfold weightedMass
    simp_rw [frequency_power_factor hK f hS]
    rw [Fin.sum_univ_four]
    simp only [sharpWeightFactor,ite_true,if_pos rfl,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),Real.one_rpow,mul_one]
    dsimp only [A,B,R]
    ring
  have hd : 0 < lpNorm p (f 0)+A*B := add_pos_of_nonneg_of_pos (lpNorm_nonneg _ _) (mul_pos hA hrest)
  unfold transformedWeights
  rw [frequency_power_factor hK f hS,hZ]
  simp only [sharpWeightFactor,ite_true,if_pos rfl,Real.one_rpow,mul_one]
  change (R*lpNorm p (f 0))/(R*(lpNorm p (f 0)+A*B)) =
    lpNorm p (f 0)/(lpNorm p (f 0)+A*B)
  field_simp [hR.ne',hd.ne'] <;> ring

/-- The case in which the transformed weight of the distinguished vector is at least one half. -/
theorem sharp_pairs_of_unbalanced_norms {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hpq : p.HolderConjugate q) (hK : 1 ≤ K)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (hrest : 0 < lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
    (hunbalanced : (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) ≤ lpNorm p (f 0)) :
    K*(lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)) ≤ weightedRows p K f := by
  have hS : 0 < weightedRows p K f := by
    unfold weightedRows
    rw [Fin.sum_univ_four]
    simp only [sharpWeightFactor,ite_true,if_pos rfl,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),one_mul]
    have hf := mul_pos (by linarith only [hK] : 0 < 2*K-1) hrest
    nlinarith only [hf,lpNorm_nonneg p (f 0)]
  let w := transformedWeights p q K f
  have hw := transformedWeights_probability (q:=q) hK f hS
  have he := largest_transformed_weight hK f hS hrest (q:=q)
  let B := (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
  let N := lpNorm p (f 0)
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos (by linarith only [hK]) _) hrest
  have hd : 0 < N+B := add_pos_of_nonneg_of_pos (lpNorm_nonneg _ _) hB
  change w 0=N/(N+B) at he
  have hw0 : 1/2 ≤ w 0 := by
    rw [he,le_div_iff₀ hd]
    have h : B ≤ N := hunbalanced
    linarith only [h]
  have hw1 : w 0 < 1 := by
    rw [he,div_lt_iff₀ hd,one_mul]
    linarith only [hB]
  have hs : 0 ≤ 1/K := one_div_nonneg.mpr (by linarith only [hK])
  have ht : 1/K ≤ 2 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hK).trans (by norm_num)
  have hBudget := heavy_weight_budget hpq.symm.lt hw.1 hw.2 hw0 hw1 hs ht
  rw [← transformed_budget_cap (q:=q) hK f hS] at hBudget
  exact sharp_pairs_of_transformed_budget hpq hK f hz hS hBudget


end HlawkaSchatten.Threshold

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.Threshold

theorem nonnegative_unbalanced_deficit {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hpq : p.HolderConjugate q) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : 0 < lpNorm p x+lpNorm p y+lpNorm p z)
    (ht : (2*K-1)^(1-q)*(lpNorm p x+lpNorm p y+lpNorm p z) ≤ lpNorm p (x+y+z)) :
    0 ≤ hlawkaDeficit p K x y z := by
  let f : Fin 4 → ι → ℝ := ![-(x+y+z),x,y,z]
  have f0 : f 0=-(x+y+z) := rfl
  have f1 : f 1=x := rfl
  have f2 : f 2=y := rfl
  have f3 : f 3=z := rfl
  have hz (i : ι) : f 0 i+f 1 i+f 2 i+f 3 i=0 := by
    rw [f0,f1,f2,f3]
    simp only [Pi.neg_apply,Pi.add_apply]
    ring
  have hrest : 0 < lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3) := by rwa [f1,f2,f3]
  have ht' : (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) ≤ lpNorm p (f 0) := by
    simpa only [f0,f1,f2,f3,lpNorm_neg] using ht
  have hP1 : f 0+f 1=-(y+z) := by rw [f0,f1]; abel
  have hP2 : f 0+f 2=-(x+z) := by rw [f0,f2]; abel
  have hP3 : f 0+f 3=-(x+y) := by rw [f0,f3]; abel
  have h := sharp_pairs_of_unbalanced_norms hpq hK f hz hrest ht'
  rw [hP1,hP2,hP3] at h
  simp only [lpNorm_neg,weightedRows,Fin.sum_univ_four,sharpWeightFactor,
    if_pos (show (0:Fin 4)=0 from rfl),ite_true,
    if_neg (by decide : (1:Fin 4)≠0),if_neg (by decide : (2:Fin 4)≠0),
    if_neg (by decide : (3:Fin 4)≠0),one_mul,f0,f1,f2,f3] at h
  rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
  simp only [tripleGap,pairGapSum,pairGap]
  linarith only [h]

private theorem threshold_gt_one : (1:ℝ) < Real.log 3 / Real.log (3/2) := by
  have hpos := Real.log_pos (by norm_num : (1:ℝ)<3/2)
  apply (lt_div_iff₀ hpos).mpr
  simpa only [one_mul] using
    Real.strictMonoOn_log (by norm_num : (3/2:ℝ) ∈ Set.Ioi 0)
      (by norm_num : (3:ℝ) ∈ Set.Ioi 0) (by norm_num : (3/2:ℝ)<3)

theorem middle_through_375_of_light
    (hLight : ∀ p : ℝ, Real.log 3 / Real.log (3/2) ≤ p → p ≤ (15/4:ℝ) →
      ∀ x y z : Fin 3 → ℝ,
        lpNorm p x + lpNorm p y + lpNorm p z = 1 →
        lpNorm p x ≤ lpNorm p (x+y+z) →
        lpNorm p y ≤ lpNorm p (x+y+z) →
        lpNorm p z ≤ lpNorm p (x+y+z) →
        lpNorm p (x+y+z) < (2*cyclicConstant p-1)^(1-p/(p-1)) →
        0 ≤ hlawkaDeficit p (cyclicConstant p) x y z) :
    ∀ p : ℝ, Real.log 3 / Real.log (3/2) ≤ p → p ≤ (15/4:ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hpW hp4 x y z
  have hp : 1 < p := threshold_gt_one.trans_le hpW
  have hK := one_le_cyclicConstant hp
  by_contra! hfail
  have hf : hlawkaDeficit p (cyclicConstant p) x y z < 0 := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    exact sub_neg.mpr hfail
  obtain ⟨u,v,w,hu,hS,hum,hvm,hwm⟩ := exists_normalized_failure
    (by positivity : 0 < p) hK x y z hf
  by_cases ht : lpNorm p (u+v+w) < (2*cyclicConstant p-1)^(1-p/(p-1))
  · exact (not_lt_of_ge (hLight p hpW hp4 u v w hS hum hvm hwm ht)) hu
  have hb : (2*cyclicConstant p-1)^(1-p/(p-1)) *
      (lpNorm p u+lpNorm p v+lpNorm p w) ≤ lpNorm p (u+v+w) := by
    rw [hS,mul_one]
    exact le_of_not_gt ht
  have h := nonnegative_unbalanced_deficit (Real.HolderConjugate.conjExponent hp) hK u v w
    (by rw [hS]; norm_num) hb
  exact (not_lt_of_ge h) hu

end HlawkaSchatten.Threshold

theorem solution :
    ∀ p : ℝ, Real.log 3 / Real.log (3 / 2) ≤ p → p ≤ 4 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp hp4
  by_cases h₁ : (199/50:ℝ)≤p
  · exact HlawkaSchatten.DiagonalCutoff4.real_three_398_to_four p h₁ hp4
  by_cases h₂ : (15/4:ℝ)≤p
  · exact HlawkaSchatten.DiagonalCutoff4.real_three_375_to_398 p h₂ (le_of_not_ge h₁)
  exact HlawkaSchatten.Threshold.middle_through_375_of_light HlawkaSchatten.DiagonalCutoff4.real_three_light_through_375 p hp (le_of_not_ge h₂)

#print axioms solution
