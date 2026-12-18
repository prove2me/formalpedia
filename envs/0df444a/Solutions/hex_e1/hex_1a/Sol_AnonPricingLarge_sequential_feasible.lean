-- Prove2me | solution 1 for AnonPricingLarge.sequential_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:56:04.508657+00:00
-- url     : https://prove2.me/submissions/f50a8a5c-eade-4813-b7ca-3c817c0644bd

import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_7d.hex_47.Def_AnonPricingLarge_SPP
import Definitions.hex_36.hex_c9.Def_QuerySampleRev_rStar

open MeasureTheory Set AnonPricingLarge QuerySampleRev Filter
open scoped ENNReal
noncomputable section

private abbrev eligible {n : ℕ} (p v : Fin n → ℝ) (k : ℕ) (i : Fin n) : Prop :=
  p i ≤ v i ∧ (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j).card < k

private lemma supply_cap {n : ℕ} (p v : Fin n → ℝ) (k : ℕ) :
    (Finset.univ.filter (fun i => p i ≤ v i ∧
    (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j).card < k)).card ≤ k := by
  classical
  let W := Finset.univ.filter (eligible p v k)
  suffices W.card ≤ k by convert! this using 5
  rcases W.eq_empty_or_nonempty with h | h
  · simp [h]
  let key (i : Fin n) := toLex (-p i,i)
  obtain ⟨i,hi,hmax⟩ := W.exists_max_image key h
  have hi' : eligible p v k i := (Finset.mem_filter.mp hi).2
  have hsub : W.erase i ⊆ Finset.univ.filter (fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j) := by
    intro j hj
    have hj' := Finset.mem_of_mem_erase hj
    have hj'' : eligible p v k j := (Finset.mem_filter.mp hj').2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, hj''.1⟩
    have hkey : key j < key i := lt_of_le_of_ne (hmax j hj') (fun he =>
      Finset.ne_of_mem_erase hj (congrArg (fun a => (ofLex a).2) he))
    simpa [key,Prod.Lex.toLex_lt_toLex] using hkey
  have hc := Finset.card_le_card hsub
  have hlt := hi'.2
  have hh := Finset.card_erase_add_one hi
  omega

private lemma eligible_meas {n : ℕ} (p : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    MeasurableSet {v | eligible p v k i} := by
  classical
  let prior (j : Fin n) := p i < p j ∨ p j = p i ∧ j < i
  have hj (j : Fin n) : MeasurableSet {v : Fin n → ℝ | prior j ∧ p j ≤ v j} := by
    by_cases h : prior j
    · simpa [h] using (measurableSet_le measurable_const (measurable_pi_apply j) : MeasurableSet {v : Fin n → ℝ | p j ≤ v j})
    · simp [h]
  have hm : Measurable (fun v : Fin n → ℝ => ∑ j : Fin n, if prior j ∧ p j ≤ v j then 1 else (0:ℕ)) := by
    apply Finset.measurable_fun_sum
    intro j _; exact Measurable.ite (hj j) measurable_const measurable_const
  have hcard : Measurable (fun v : Fin n → ℝ => (Finset.univ.filter (fun j => prior j ∧ p j ≤ v j)).card) := by
    convert! hm using 1
    funext v
    rw [← Finset.sum_filter]; simp
  exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter (measurableSet_lt hcard measurable_const)

private lemma eligible_update {n : ℕ} (p v : Fin n → ℝ) (k : ℕ) (i : Fin n) (r : ℝ) :
    eligible p (Function.update v i r) k i ↔ p i ≤ r ∧
      (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j).card < k := by
  classical
  unfold eligible
  rw [Function.update_self]
  have he : (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ Function.update v i r j) =
      (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j) := by
    apply Finset.filter_congr
    intro j _
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  rw [he]

theorem solution {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) : SPP k F ≤ OPT k F := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply iSup_le; intro p; apply iSup_le; intro hp
  let M : Mechanism n := ⟨fun v i => if eligible p v k i then 1 else 0,
    fun v i => if eligible p v k i then p i else 0⟩
  have hA (i : Fin n) : Measurable (fun v => M.alloc v i) := Measurable.ite (eligible_meas p k i) measurable_const measurable_const
  have hP (i : Fin n) : Measurable (fun v => M.pay v i) := Measurable.ite (eligible_meas p k i) measurable_const measurable_const
  have hU (i : Fin n) (r : ℝ) : Measurable (fun v : Fin n → ℝ => Function.update v i r) := measurable_update_left
  have halloc (v i) : 0 ≤ M.alloc v i ∧ M.alloc v i ≤ 1 := by dsimp [M]; split <;> norm_num
  have hpay (v i) : 0 ≤ M.pay v i ∧ M.pay v i ≤ p i := by dsimp [M]; split <;> simp [hp]
  have hi (i : Fin n) : Integrable (fun v => M.pay v i) (profileLaw F) := Integrable.of_bound (hP i).aestronglyMeasurable (p i)
    (.of_forall fun v => by simpa [Real.norm_eq_abs,abs_of_nonneg (hpay v i).1] using (hpay v i).2)
  have hip (i : Fin n) (r : ℝ) : Integrable (fun v => M.pay (Function.update v i r) i) (profileLaw F) :=
    Integrable.of_bound ((hP i).comp (hU i r)).aestronglyMeasurable (p i)
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hpay _ _).1]; exact (hpay _ _).2)
  have hia (i : Fin n) (r : ℝ) : Integrable (fun v => M.alloc (Function.update v i r) i) (profileLaw F) :=
    Integrable.of_bound ((hA i).comp (hU i r)).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (halloc _ _).1]; exact (halloc _ _).2)
  have hf : IsFeasibleBIC k F M := by
    refine ⟨measurable_pi_lambda _ hA,measurable_pi_lambda _ hP,halloc,?_,hip,hi,?_,?_⟩
    · intro v
      change (∑ i, if eligible p v k i then (1:ℝ) else 0) ≤ _
      simp only [Finset.sum_boole]
      exact_mod_cast supply_cap p v k
    · intro i t r _ _
      apply integral_mono ((hia i r).const_mul t |>.sub (hip i r)) ((hia i t).const_mul t |>.sub (hip i t))
      intro v
      dsimp [M]
      simp only [eligible_update]
      by_cases ha : (Finset.univ.filter (fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j)).card < k
      · by_cases ht : p i ≤ t <;> by_cases hr : p i ≤ r <;> simp [ha,ht,hr] <;> linarith
      · simp [ha]
    · intro i t _
      apply integral_nonneg
      intro v
      dsimp [M]
      simp only [eligible_update]
      split_ifs <;> simp_all
  unfold OPT
  apply le_iSup_of_le M
  apply le_iSup_of_le hf
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun i _ => hi i))
    (Filter.Eventually.of_forall fun v => Finset.sum_nonneg (fun i _ => (hpay v i).1))]
  apply le_of_eq
  apply lintegral_congr
  intro v
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hpay v i).1)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [M]
  split_ifs <;> simp_all [eligible]
