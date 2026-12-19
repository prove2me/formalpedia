-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.haarEntryMoments
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T16:41:37.777525+00:00
-- url     : https://prove2.me/submissions/a3394cde-ca31-4c34-9b41-c2546fc0428d

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

namespace HaarMoment
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {m : ℕ}
abbrev G (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
local instance prob : IsProbabilityMeasure (Schur.unitaryHaar m) := ⟨Measure.haarMeasure_self⟩

set_option maxHeartbeats 1600000 in
lemma rotation (j k : Fin m) (h : j ≠ k) (r : ℝ) (z : ℂ)
    (hn : r*r + Complex.normSq z = 1) :
    ∃ V : G m, ∀ (U : G m) i, (U * V).val i j = U i j * (r:ℂ) + U i k * z := by
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun x y =>
    if y = j then (if x = j then (r:ℂ) else 0) + (if x = k then z else 0)
    else if y = k then (if x = j then -star z else 0) + (if x = k then (r:ℂ) else 0)
    else if x = y then 1 else 0
  have e : (r:ℂ)*r + star z*z = 1 := by
    simpa [Complex.normSq_eq_conj_mul_self,← starRingEnd_apply] using congrArg Complex.ofReal hn
  rw [← starRingEnd_apply] at e
  have a : A ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    ext x y
    have jj : ∀ t, A t j = (if t = j then (r:ℂ) else 0) + (if t = k then z else 0) := by intro t; simp [A]
    have kk : ∀ t, A t k = (if t = j then -star z else 0) + (if t = k then (r:ℂ) else 0) := by intro t; simp [A,h.symm]
    have oj : A j y = (if y = j then (r:ℂ) else if y = k then -star z else 0) := by
      by_cases g : y = j; · subst y; simp [A,h]
      simp [A,h,g,Ne.symm g]
    have ok : A k y = (if y = j then z else if y = k then (r:ℂ) else 0) := by
      by_cases g : y = k; · subst y; simp [A,h.symm]
      simp [A,h,h.symm,g,Ne.symm g]
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [conjTranspose_apply]
    have si (p : Prop) [Decidable p] (c : ℂ) : star (if p then c else 0) = if p then star c else 0 := by split <;> simp
    by_cases hx : x = j
    · subst x
      simp only [jj,star_add,si,star_zero,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
      try simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,oj,ok]
      simp only [star_neg,star_star,show star (r:ℂ) = r by simp]
      by_cases a1 : y = j
      · subst y; simp [h.symm,e] <;> ring
      by_cases a2 : y = k
      · subst y; simp [h,h.symm] <;> first | linear_combination e | ring
      simp [a1,a2,Ne.symm a1,Ne.symm a2]
    by_cases hy : x = k
    · subst x
      simp only [kk,star_add,si,star_zero,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
      try simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,oj,ok]
      simp only [star_neg,star_star,show star (r:ℂ) = r by simp]
      by_cases a1 : y = j
      · subst y; simp [h.symm,e] <;> ring
      by_cases a2 : y = k
      · subst y; simp [h,h.symm] <;> first | linear_combination e | ring
      simp [a1,a2,Ne.symm a1,Ne.symm a2]
    have xx (t) : A t x = if t = x then 1 else 0 := by simp [A,hx,hy]
    simp only [xx,apply_ite,star_zero,star_one,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    by_cases g : y = j
    · subst y; simp [jj,hx,hy]
    by_cases g' : y = k
    · subst y; simp [kk,hx,hy]
    simp [A,g,g']
  refine ⟨⟨A,a⟩,fun U i => ?_⟩
  change (U.val * A) i j = _
  simp [A,Matrix.mul_apply,mul_add,mul_ite,Finset.sum_add_distrib]

def p (i j : Fin m) (U : G m) := Complex.normSq (U i j)
lemma cont (i j : Fin m) : Continuous (p i j) := by
  unfold p
  exact Complex.continuous_normSq.comp (Continuous.matrix_elem continuous_subtype_val i j)
lemma int (i j k : Fin m) :
    Integrable (fun U => p i j U * p i k U) (Schur.unitaryHaar m) :=
  ((cont i j).mul (cont i k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma invariance (i j k : Fin m) (h : j ≠ k) (r : ℝ) (z : ℂ)
    (hn : r*r + Complex.normSq z = 1) :
    (∫ U : G m, Complex.normSq (U i j * (r:ℂ) + U i k * z) ^ 2 ∂Schur.unitaryHaar m) =
    ∫ U, p i j U ^ 2 ∂Schur.unitaryHaar m := by
  obtain ⟨V,hV⟩ := rotation j k h r z hn
  have haar : (Schur.unitaryHaar m).IsHaarMeasure := by unfold Schur.unitaryHaar; infer_instance
  have inst : (Schur.unitaryHaar m).IsMulRightInvariant := by
    constructor
    intro g
    have hm : IsProbabilityMeasure ((Schur.unitaryHaar m).map (· * g)) := by
      constructor
      rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]
      simp
    apply Measure.isHaarMeasure_eq_of_isProbabilityMeasure
  simpa only [p,hV] using integral_mul_right_eq_self (μ := Schur.unitaryHaar m)
    (fun U : G m => p i j U ^ 2) V


lemma rowSum (U : G m) (i : Fin m) : ∑ j, p i j U = 1 := by
  have h : U.val * U.valᴴ = 1 := U.property.2
  have e := congrArg (fun X : Matrix (Fin m) (Fin m) ℂ => (X i i).re) h
  simpa [p,Matrix.mul_apply,Matrix.conjTranspose_apply,← starRingEnd_apply,Complex.mul_conj,
    Complex.re_sum] using e

def moment (i j : Fin m) := ∫ U, p i j U ^ 2 ∂Schur.unitaryHaar m
lemma same (i j k : Fin m) : moment i k = moment i j := by
  by_cases h : j = k
  · rw [h]
  simpa [moment,p] using invariance i j k h 0 1 (by simp)

def q (a b z : ℂ) := Complex.normSq (a + b * z) ^ 2
lemma pol (a b : ℂ) : q a b 1 + q a b (-1) + q a b Complex.I + q a b (-Complex.I) =
    4 * (Complex.normSq a ^ 2 + Complex.normSq b ^ 2) +
      16 * (Complex.normSq a * Complex.normSq b) := by
  simp [q,Complex.normSq_apply]
  ring

lemma intq (i j k : Fin m) (z : ℂ) :
    Integrable (fun U : G m => q (U i j) (U i k) z) (Schur.unitaryHaar m) := by
  have ha : Continuous (fun U : G m => U.val i j) :=
    Continuous.matrix_elem continuous_subtype_val i j
  have hb : Continuous (fun U : G m => U.val i k) :=
    Continuous.matrix_elem continuous_subtype_val i k
  exact ((Complex.continuous_normSq.comp (ha.add (hb.mul continuous_const))).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma evalq (i j k : Fin m) (h : j ≠ k) (z : ℂ) (hz : Complex.normSq z = 1) :
    (∫ U : G m, q (U i j) (U i k) z ∂Schur.unitaryHaar m) = 4 * moment i j := by
  let r := Real.sqrt (1/2)
  have hr : r*r = 1/2 := Real.mul_self_sqrt (by norm_num)
  have hrr : Complex.normSq (r:ℂ) = 1/2 := by simpa [Complex.normSq_apply] using hr
  have hn : r*r + Complex.normSq (z * (r:ℂ)) = 1 := by
    rw [map_mul,hz,hrr,hr]; norm_num
  unfold moment
  rw [← invariance i j k h r _ hn,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [← mul_assoc (U.val i k),← add_mul,map_mul,hrr]
  unfold q
  ring


lemma sqInt (i j : Fin m) : Integrable (fun U => p i j U ^ 2) (Schur.unitaryHaar m) := by
  simpa only [sq] using int i j j

def pair (i j k : Fin m) := ∫ U, p i j U * p i k U ∂Schur.unitaryHaar m

lemma distinct (i j k : Fin m) (h : j ≠ k) : 2 * pair i j k = moment i j := by
  have he := congrArg (fun f : G m → ℝ => ∫ U, f U ∂Schur.unitaryHaar m)
    (funext (fun U : G m => pol (U i j) (U i k)))
  change _ = ∫ U, 4 * (p i j U ^ 2 + p i k U ^ 2) +
    16 * (p i j U * p i k U) ∂Schur.unitaryHaar m at he
  have q1 := intq i j k 1
  have q2 := intq i j k (-1)
  have q3 := intq i j k Complex.I
  have q4 := intq i j k (-Complex.I)
  erw [integral_add ((q1.add q2).add q3) q4,integral_add (q1.add q2) q3,integral_add q1 q2,
    evalq i j k h 1 (by simp),evalq i j k h (-1) (by simp),evalq i j k h Complex.I (by simp),
    evalq i j k h (-Complex.I) (by simp),
    integral_add (((sqInt i j).add (sqInt i k)).const_mul 4) ((int i j k).const_mul 16),
    integral_const_mul,integral_const_mul,integral_add (sqInt i j) (sqInt i k)] at he
  have es := same i j k
  unfold moment at he es ⊢
  unfold pair
  linarith

lemma total (i j : Fin m) :
    2 * (∫ U, p i j U ∂Schur.unitaryHaar m) = ((m:ℝ)+1) * moment i j := by
  have e (k : Fin m) : 2 * pair i j k = moment i j + (if k = j then moment i j else 0) := by
    by_cases h : k = j
    · subst k; simp [pair,moment,sq,two_mul]
    · rw [if_neg h,add_zero,distinct i j k (Ne.symm h)]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => e k)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
  unfold pair at he
  rw [← integral_finsetSum _ (fun k _ => int i j k)] at he
  simp only [← Finset.mul_sum,rowSum,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  rw [add_mul,one_mul]
  exact he
end HaarMoment
open HaarMoment

theorem solution (M : ℕ) (hM : 0 < M) (i j : Fin M) :
    (Integrable (fun U : Matrix.unitaryGroup (Fin M) ℂ => Complex.normSq (U i j) ^ 2)
      (Schur.unitaryHaar M) ∧
    (∫ U : Matrix.unitaryGroup (Fin M) ℂ, Complex.normSq (U i j) ^ 2
      ∂(Schur.unitaryHaar M)) = 2 / ((M : ℝ) ^ 2 + M)) ∧
    ∀ k : Fin M, j ≠ k →
      Integrable (fun U : Matrix.unitaryGroup (Fin M) ℂ =>
        Complex.normSq (U i j) * Complex.normSq (U i k)) (Schur.unitaryHaar M) ∧
      (∫ U : Matrix.unitaryGroup (Fin M) ℂ,
        Complex.normSq (U i j) * Complex.normSq (U i k) ∂(Schur.unitaryHaar M)) =
          1 / ((M : ℝ) ^ 2 + M) := by
  have inst : IsProbabilityMeasure (Schur.unitaryHaar M) := ⟨Measure.haarMeasure_self⟩
  have he (k : Fin M) :
      2 * (∫ U, p i k U ∂Schur.unitaryHaar M) = ((M:ℝ)+1) * moment i j := by
    rw [total,same i j k]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => he k)
  have hi (k : Fin M) : Integrable (p i k) (Schur.unitaryHaar M) :=
    (cont i k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun k _ => hi k)] at h
  simp only [rowSum,integral_const,probReal_univ,one_smul,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hz : 0 < (M:ℝ)^2 + M := by positivity
  have hm : moment i j = 2 / ((M:ℝ)^2 + M) := by
    apply (eq_div_iff hz.ne').mpr
    linarith
  refine ⟨⟨sqInt i j,hm⟩,fun k hk => ⟨int i j k,?_⟩⟩
  change pair i j k = _
  have hd := distinct i j k hk
  rw [hm] at hd
  rw [div_eq_mul_inv,one_mul]
  rw [div_eq_mul_inv] at hd
  linarith

end
