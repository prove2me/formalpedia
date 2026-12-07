-- Prove2me | solution 1 for StaticProphetSec.demand_depends_on_parameters
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T18:32:24.992689+00:00
-- url     : https://prove2.me/submissions/0150c9ee-58ef-44b6-8022-90e815e725fc

import Mathlib
import Definitions.hex_7b.hex_a6.Def_StaticProphetSec_UT
import Definitions.hex_43.hex_82.Def_StaticProphetSec_AR
import Definitions.hex_03.hex_69.Def_StaticProphetSec_expUtil
import Definitions.hex_1b.hex_d3.Def_StaticProphetSec_expAR
import Definitions.hex_47.hex_84.Def_StaticProphetSec_tieParam
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE

open MeasureTheory StaticProphetSec CommitteeVoting.SingleVoter
open scoped ENNReal

private lemma lintegral_pi_prod {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h : Fin n → ℝ → ℝ≥0∞)
    (hm : ∀ i, Measurable (h i)) :
    ∫⁻ V, ∏ i : Fin n, h i (V i) ∂Measure.pi μ =
      ∏ i : Fin n, ∫⁻ v, h i v ∂(μ i) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hsucc : (fun j : Fin m => μ (Fin.succAbove 0 j)) = (fun j : Fin m => μ j.succ) := by
      ext j; simp
    have h1 : ∫⁻ V, ∏ i : Fin (m + 1), h i (V i) ∂Measure.pi μ =
        ∫⁻ p, (∏ i : Fin (m + 1), h i ((e.symm p) i))
          ∂((μ 0).prod (Measure.pi (fun j : Fin m => μ j.succ))) := by
      have hmap : ((μ 0).prod (Measure.pi (fun j : Fin m => μ j.succ))).map e.symm =
          Measure.pi μ := by
        rw [← hsucc, ← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
        simp [e]
      rw [← hmap, lintegral_map (by fun_prop) e.symm.measurable]
    rw [h1]
    have hsplit : ∀ p : ℝ × (Fin m → ℝ),
        (∏ i : Fin (m + 1), h i ((e.symm p) i)) =
          h 0 p.1 * ∏ j : Fin m, h j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hsplit]
    have hm2 : Measurable (fun V' : Fin m → ℝ => ∏ j : Fin m, h j.succ (V' j)) :=
      Finset.measurable_prod _ fun j _ => (hm j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (f := h 0) (g := fun V' : Fin m → ℝ => ∏ j : Fin m, h j.succ (V' j))
      (hm 0).aemeasurable hm2.aemeasurable]
    rw [ih (fun j => μ j.succ) (fun j => h j.succ) (fun j => hm j.succ), Fin.prod_univ_succ]

private noncomputable def coordWeight (t p : ℝ) (inA : Bool) (v : ℝ) : ℝ≥0∞ :=
  if inA then
    if t < v then 1 else if v = t then ENNReal.ofReal p else 0
  else
    if v < t then 1 else if v = t then ENNReal.ofReal (1 - p) else 0

private lemma measurable_coordWeight (t p : ℝ) (inA : Bool) :
    Measurable (coordWeight t p inA) := by
  unfold coordWeight
  cases inA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Measurable.ite (measurableSet_Iio) measurable_const
      (Measurable.ite (measurableSet_singleton t) measurable_const measurable_const)
  · simp only [↓reduceIte]
    exact Measurable.ite (measurableSet_Ioi) measurable_const
      (Measurable.ite (measurableSet_singleton t) measurable_const measurable_const)

private lemma sum_coinProb_indicator_eq_prod {n : ℕ} (t p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (V : Fin n → ℝ) (A : Finset (Fin n)) :
    ∑ B : Fin n → Bool, coinProb p B * (if eligibleSet t V B = A then (1 : ℝ≥0∞) else 0) =
      ∏ i : Fin n, coordWeight t p (decide (i ∈ A)) (V i) := by
  have hind : ∀ B : Fin n → Bool,
      (if eligibleSet t V B = A then (1 : ℝ≥0∞) else 0) =
        ∏ i : Fin n, if ((t < V i ∨ (V i = t ∧ B i = true)) ↔ i ∈ A) then (1 : ℝ≥0∞) else 0 := by
    intro B
    by_cases hEq : eligibleSet t V B = A
    · rw [if_pos hEq, Eq.comm, Finset.prod_eq_one]
      intro i _
      have hi : i ∈ eligibleSet t V B ↔ i ∈ A := by rw [hEq]
      simp only [eligibleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    · rw [if_neg hEq]
      have hne : ∃ i : Fin n, ¬ ((t < V i ∨ (V i = t ∧ B i = true)) ↔ i ∈ A) := by
        by_contra hall
        push Not at hall
        apply hEq
        ext i
        simpa [eligibleSet] using hall i
      rcases hne with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [hind, coinProb, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if b = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) *
      if ((t < V i ∨ (V i = t ∧ b = true)) ↔ i ∈ A) then 1 else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  have hp_sum : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  by_cases hiA : i ∈ A
  · simp only [coordWeight, hiA, decide_true, ↓reduceIte]
    rcases lt_trichotomy (V i) t with hlt | heq | hgt
    · have h1 : ¬ (t < V i) := not_lt.mpr hlt.le
      have h2 : V i ≠ t := hlt.ne
      simp [h1, h2]
    · simp [heq]
    · simp [hgt, hp_sum]
  · simp only [coordWeight, hiA, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases lt_trichotomy (V i) t with hlt | heq | hgt
    · have h1 : ¬ (t < V i) := not_lt.mpr hlt.le
      have h2 : V i ≠ t := hlt.ne
      simp [hlt, h1, h2, hp_sum]
    · simp [heq]
    · have h1 : ¬ (V i < t) := not_lt.mpr hgt.le
      have h2 : V i ≠ t := hgt.ne'
      simp [h1, h2, hgt]

private lemma measure_real_partition (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    ν.real (Set.Iio t) + ν.real {t} + ν.real (Set.Ioi t) = 1 := by
  have hd1 : Disjoint (Set.Iio t) {t} := Set.disjoint_left.mpr (fun _ hx ht => hx.ne ht)
  have hd2 : Disjoint (Set.Iio t ∪ {t}) (Set.Ioi t) := by
    rw [Set.disjoint_union_left]
    exact ⟨Set.disjoint_left.mpr (fun _ h1 h2 => lt_asymm h1 (Set.mem_Ioi.mp h2)),
      Set.disjoint_left.mpr (fun _ h1 h2 => (Set.mem_Ioi.mp h2).ne' h1)⟩
  have hunion : Set.Iio t ∪ {t} ∪ Set.Ioi t = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    rcases lt_trichotomy x t with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← measureReal_union hd1 (measurableSet_singleton t),
    ← measureReal_union hd2 measurableSet_Ioi, hunion]
  simp [measureReal_def]

private lemma lintegral_coordWeight_true (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t p : ℝ) (hp0 : 0 ≤ p) :
    ∫⁻ v, coordWeight t p true v ∂ν =
      ENNReal.ofReal (ν.real (Set.Ioi t) + p * ν.real {t}) := by
  have heq : ∀ v, coordWeight t p true v =
      Set.indicator (Set.Ioi t) (fun _ => (1 : ℝ≥0∞)) v +
        Set.indicator {t} (fun _ => ENNReal.ofReal p) v := by
    intro v
    simp only [coordWeight, ↓reduceIte, Set.indicator, Set.mem_Ioi,
      Set.mem_singleton_iff]
    rcases lt_trichotomy v t with hlt | rfl | hgt
    · simp [not_lt.mpr hlt.le, hlt.ne]
    · simp
    · simp [hgt, hgt.ne']
  simp_rw [heq]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi, lintegral_indicator (measurableSet_singleton t),
    setLIntegral_const, setLIntegral_const, one_mul,
    ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hp0 measureReal_nonneg),
    ENNReal.ofReal_mul hp0, ofReal_measureReal, ofReal_measureReal]

private lemma lintegral_coordWeight_false (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t p : ℝ) (hp1 : p ≤ 1) :
    ∫⁻ v, coordWeight t p false v ∂ν =
      ENNReal.ofReal (1 - (ν.real (Set.Ioi t) + p * ν.real {t})) := by
  have heq : ∀ v, coordWeight t p false v =
      Set.indicator (Set.Iio t) (fun _ => (1 : ℝ≥0∞)) v +
        Set.indicator {t} (fun _ => ENNReal.ofReal (1 - p)) v := by
    intro v
    simp only [coordWeight, Bool.false_eq_true, ↓reduceIte, Set.indicator,
      Set.mem_Iio, Set.mem_singleton_iff]
    rcases lt_trichotomy v t with hlt | rfl | hgt
    · simp [hlt, hlt.ne]
    · simp
    · simp [not_lt.mpr hgt.le, hgt.ne']
  simp_rw [heq]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator measurableSet_Iio, lintegral_indicator (measurableSet_singleton t),
    setLIntegral_const, setLIntegral_const, one_mul]
  have hpart : ν.real (Set.Iio t) + (1 - p) * ν.real {t} =
      1 - (ν.real (Set.Ioi t) + p * ν.real {t}) := by
    linarith [measure_real_partition ν t]
  rw [← hpart, ENNReal.ofReal_add measureReal_nonneg (mul_nonneg (by linarith) measureReal_nonneg),
    ENNReal.ofReal_mul (by linarith), ofReal_measureReal, ofReal_measureReal]

private lemma tieParam_mem_Icc {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    0 ≤ tieParam μ t p i ∧ tieParam μ t p i ≤ 1 := by
  unfold tieParam
  refine ⟨add_nonneg measureReal_nonneg (mul_nonneg hp0 measureReal_nonneg), ?_⟩
  have hd : Disjoint (Set.Ioi t) {t} := Set.disjoint_left.mpr (fun _ h1 h2 => h1.ne' h2)
  have h1 : (μ i).real (Set.Ioi t) + p * (μ i).real {t} ≤
      (μ i).real (Set.Ioi t) + (μ i).real {t} := by
    nlinarith [measureReal_nonneg (μ := μ i) (s := {t})]
  have h2 : (μ i).real (Set.Ioi t) + (μ i).real {t} ≤ 1 := by
    rw [← measureReal_union hd (measurableSet_singleton t)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  linarith

private lemma lintegral_demand_eq_pbE {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ∫⁻ V, ∑ B : Fin n → Bool, coinProb p B * ENNReal.ofReal (f (demand t V B)) ∂Measure.pi μ =
      ENNReal.ofReal (pbE f (tieParam μ t p)) := by
  have hpoint : ∀ V : Fin n → ℝ,
      ∑ B : Fin n → Bool, coinProb p B * ENNReal.ofReal (f (demand t V B)) =
      ∑ A : Finset (Fin n), ENNReal.ofReal (f A.card) *
        ∏ i : Fin n, coordWeight t p (decide (i ∈ A)) (V i) := by
    intro V
    have hsplit : ∀ B : Fin n → Bool,
        ENNReal.ofReal (f (demand t V B)) =
          ∑ A : Finset (Fin n), ENNReal.ofReal (f A.card) *
            (if eligibleSet t V B = A then 1 else 0) := by
      intro B
      simp [demand]
    simp_rw [hsplit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← sum_coinProb_indicator_eq_prod t p hp0 hp1 V A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    ring
  simp_rw [hpoint]
  have hmeas_term : ∀ A : Finset (Fin n),
      Measurable (fun V : Fin n → ℝ =>
        ENNReal.ofReal (f A.card) * ∏ i : Fin n, coordWeight t p (decide (i ∈ A)) (V i)) :=
    fun A => Measurable.const_mul
      (Finset.measurable_prod _ fun i _ =>
        (measurable_coordWeight t p (decide (i ∈ A))).comp (measurable_pi_apply i)) _
  rw [lintegral_finsetSum _ (fun A _ => hmeas_term A)]
  have hterm : ∀ A : Finset (Fin n),
      ∫⁻ V, ENNReal.ofReal (f A.card) * ∏ i : Fin n, coordWeight t p (decide (i ∈ A)) (V i)
          ∂Measure.pi μ =
        ENNReal.ofReal (f A.card * pbWeight (tieParam μ t p) Finset.univ A) := by
    intro A
    have hmeas_prod : Measurable (fun V : Fin n → ℝ =>
        ∏ i : Fin n, coordWeight t p (decide (i ∈ A)) (V i)) :=
      Finset.measurable_prod _ fun i _ =>
        (measurable_coordWeight t p (decide (i ∈ A))).comp (measurable_pi_apply i)
    rw [lintegral_const_mul _ hmeas_prod,
      lintegral_pi_prod μ _ (fun i => measurable_coordWeight t p (decide (i ∈ A)))]
    have hprod : ∏ i : Fin n, ∫⁻ v, coordWeight t p (decide (i ∈ A)) v ∂(μ i) =
        ENNReal.ofReal (pbWeight (tieParam μ t p) Finset.univ A) := by
      rw [← Finset.prod_mul_prod_compl A]
      have hA : ∏ i ∈ A, ∫⁻ v, coordWeight t p (decide (i ∈ A)) v ∂(μ i) =
          ENNReal.ofReal (∏ i ∈ A, tieParam μ t p i) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (tieParam_mem_Icc μ t p hp0 hp1 i).1)]
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [hi, decide_true]
        exact lintegral_coordWeight_true (μ i) t p hp0
      have hAc : ∏ i ∈ Aᶜ, ∫⁻ v, coordWeight t p (decide (i ∈ A)) v ∂(μ i) =
          ENNReal.ofReal (∏ i ∈ Finset.univ \ A, (1 - tieParam μ t p i)) := by
        rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (tieParam_mem_Icc μ t p hp0 hp1 i).2)]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : i ∉ A := Finset.mem_compl.mp hi
        simp only [hnot, decide_false]
        exact lintegral_coordWeight_false (μ i) t p hp1
      rw [hA, hAc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (tieParam_mem_Icc μ t p hp0 hp1 i).1)]
      rfl
    rw [hprod, ← ENNReal.ofReal_mul (hf A.card)]
  simp_rw [hterm]
  have hnonneg : ∀ A : Finset (Fin n),
      0 ≤ f A.card * pbWeight (tieParam μ t p) Finset.univ A := fun A =>
    mul_nonneg (hf A.card) (mul_nonneg
      (Finset.prod_nonneg fun i _ => (tieParam_mem_Icc μ t p hp0 hp1 i).1)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (tieParam_mem_Icc μ t p hp0 hp1 i).2))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => hnonneg A)]
  congr 1
  unfold pbE pbPMF
  simp_rw [Finset.mul_sum]
  have hinner : ∀ x ∈ Finset.range (n + 1),
      ∑ A ∈ Finset.powersetCard x (Finset.univ : Finset (Fin n)),
        f x * pbWeight (tieParam μ t p) Finset.univ A =
      ∑ A ∈ Finset.powersetCard x (Finset.univ : Finset (Fin n)),
        f A.card * pbWeight (tieParam μ t p) Finset.univ A := by
    intro x _
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun A _ => rfl)
    ext A
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A), rfl⟩
  · intro ℓ₁ _ ℓ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Iio 0) = 0)
    (t p : ℝ) (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expUtil k μ t p = ENNReal.ofReal (pbE (UT k) (tieParam μ t p)) ∧
    expAR k μ t p = ENNReal.ofReal (pbE (AR k) (tieParam μ t p)) := by
  refine ⟨?_, ?_⟩
  · exact lintegral_demand_eq_pbE μ t p hp0 hp1 (UT k) (fun d => le_min zero_le_one (by positivity))
  · exact lintegral_demand_eq_pbE μ t p hp0 hp1 (AR k) (fun d => le_min zero_le_one (by positivity))
