-- Prove2me | solution 1 for KallMayerSLP.Bonferroni.lp_feasible_nonempty_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:45.556511+00:00
-- url     : https://prove2.me/submissions/aa1d91e3-82a7-4d1f-a998-5786abaa2120

import Mathlib
import Definitions.hex_47.hex_74.Def_KallMayerSLP_Bonferroni_binomialMoment
import Definitions.hex_4a.hex_91.Def_KallMayerSLP_Bonferroni_exceedanceEvent
import Definitions.hex_34.hex_9c.Def_KallMayerSLP_Bonferroni_jointCDF
import Definitions.hex_ad.hex_d4.Def_KallMayerSLP_Bonferroni_lpMin
import Definitions.hex_15.hex_26.Def_KallMayerSLP_Bonferroni_lpMax
import Definitions.hex_cc.hex_1e.Def_KallMayerSLP_Bonferroni_vMinClosedForm
import Definitions.hex_e2.hex_a7.Def_KallMayerSLP_Bonferroni_vMaxClosedForm
import Definitions.hex_07.hex_13.Def_KallMayerSLP_Bonferroni_occurrenceCount
import Definitions.hex_7a.hex_3f.Def_KallMayerSLP_Bonferroni_lpFeasible

/-
The probability and LP helper proofs below are adapted from the public accepted
proof of KallMayerSLP.Bonferroni.eq_3_15_boole_bonferroni by Secousses,
submission f2e37cdd-da1d-4291-b4bd-19f0e0d1188f (2026-11-24).
The count-distribution witness and attainment conclusions are exposed directly;
all reused helpers retain complete proofs from the original definitions.
-/
set_option autoImplicit false

open MeasureTheory KallMayerSLP.Bonferroni

namespace Round3Kall

/-! ### PartL1 -/
/-- `ν` as a real function is a finite sum of indicators, hence measurable. -/
lemma L1_measurable_nu {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (B : Fin r → Set Ω)
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (fun ω => (occurrenceCount B ω : ℝ)) := by
  have : (fun ω => (occurrenceCount B ω : ℝ)) =
      fun ω => ∑ i, (B i).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    classical
    rw [occurrenceCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ω ∈ B i <;> simp [h]
  rw [this]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (hB i)

lemma L1_meas_level {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (B : Fin r → Set Ω)
    (hB : ∀ i, MeasurableSet (B i)) (m : ℕ) : MeasurableSet {ω | occurrenceCount B ω = m} := by
  have : {ω | occurrenceCount B ω = m} =
      (fun ω => (occurrenceCount B ω : ℝ)) ⁻¹' {(m : ℝ)} := by
    ext ω; simp
  rw [this]
  exact L1_measurable_nu B hB (measurableSet_singleton _)

lemma L1_le {Ω : Type*} {r : ℕ} (B : Fin r → Set Ω) (ω : Ω) : occurrenceCount B ω ≤ r := by
  classical
  unfold occurrenceCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma L1_point {Ω : Type*} {r : ℕ} (B : Fin r → Set Ω) (g : ℕ → ℝ) (hg : g 0 = 0) (ω : Ω) :
    g (occurrenceCount B ω) = ∑ i : Fin r,
      {ω | occurrenceCount B ω = (i : ℕ) + 1}.indicator (fun _ => g ((i : ℕ) + 1)) ω := by
  have hle := L1_le B ω
  rcases Nat.eq_zero_or_pos (occurrenceCount B ω) with h | h
  · rw [h, hg]; symm; apply Finset.sum_eq_zero; intro i _; simp [h]
  · obtain ⟨m, hm⟩ : ∃ m, occurrenceCount B ω = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have hmr : m < r := by omega
    rw [Finset.sum_eq_single ⟨m, hmr⟩]
    · simp [hm]
    · intro j _ hj
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm]
      rw [if_neg]
      intro h'
      apply hj
      ext
      simp only
      omega
    · intro h; exact absurd (Finset.mem_univ _) h

lemma L1_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℕ}
    (B : Fin r → Set Ω) (hB : ∀ i, MeasurableSet (B i)) (g : ℕ → ℝ) (hg : g 0 = 0) :
    ∫ ω, g (occurrenceCount B ω) ∂μ =
      ∑ i : Fin r, g ((i : ℕ) + 1) * μ.real {ω | occurrenceCount B ω = (i : ℕ) + 1} := by
  rw [show (fun ω => g (occurrenceCount B ω)) = fun ω => ∑ i : Fin r,
      {ω | occurrenceCount B ω = (i : ℕ) + 1}.indicator (fun _ => g ((i : ℕ) + 1)) ω
    from funext (L1_point B g hg)]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (L1_meas_level B hB _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (L1_meas_level B hB _), smul_eq_mul, mul_comm]

lemma L1_point_choose {Ω : Type*} {r : ℕ} (B : Fin r → Set Ω) (k : ℕ) (ω : Ω) :
    ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
      (⋂ i ∈ I, B i).indicator (fun _ => (1 : ℝ)) ω = ((occurrenceCount B ω).choose k : ℝ) := by
  classical
  unfold occurrenceCount
  set S := Finset.univ.filter fun i => ω ∈ B i with hS
  have h1 : ∀ I : Finset (Fin r),
      (⋂ i ∈ I, B i).indicator (fun _ => (1 : ℝ)) ω = if I ⊆ S then 1 else 0 := by
    intro I
    simp [Set.indicator_apply, Finset.subset_iff, S]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.card_powersetCard]
  congr 2
  ext I
  simp [Finset.mem_powersetCard, Finset.mem_filter, and_comm]

lemma L1_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℕ}
    (B : Fin r → Set Ω) (hB : ∀ i, MeasurableSet (B i)) (k : ℕ) :
    binomialMoment μ B k = ∫ ω, ((occurrenceCount B ω).choose k : ℝ) ∂μ := by
  unfold binomialMoment
  have hm : ∀ I : Finset (Fin r), MeasurableSet (⋂ i ∈ I, B i) :=
    fun I => Finset.measurableSet_biInter I (fun i _ => hB i)
  rw [show (fun ω => ((occurrenceCount B ω).choose k : ℝ)) = fun ω =>
      ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
        (⋂ i ∈ I, B i).indicator (fun _ => (1 : ℝ)) ω
    from funext fun ω => (L1_point_choose B k ω).symm]
  rw [integral_finsetSum _ (fun I _ => (integrable_const _).indicator (hm I))]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_indicator_const _ (hm I), smul_eq_mul, mul_one]

/-- (L1) The distribution of the number of occurring events is a feasible point of (3.14) whose
objective value is the probability of the union. -/
theorem data_feasible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (B : Fin r → Set Ω) (hB : ∀ i, MeasurableSet (B i)) :
    ∃ v : Fin r → ℝ, v ∈ lpFeasible r (binomialMoment μ B 1) (binomialMoment μ B 2) ∧
      ∑ i, v i = μ.real (⋃ i, B i) := by
  refine ⟨fun i => μ.real {ω | occurrenceCount B ω = (i : ℕ) + 1},
    ⟨?_, ?_, fun i => measureReal_nonneg⟩, ?_⟩
  · rw [L1_moment μ B hB 1, L1_integral μ B hB (fun m => (m.choose 1 : ℝ)) (by simp)]
    simp
  · rw [L1_moment μ B hB 2, L1_integral μ B hB (fun m => (m.choose 2 : ℝ)) (by simp)]
  · have h := L1_integral μ B hB (fun m => if m = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, if_false, one_mul] at h
    rw [← h]
    have hU : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hB
    rw [← integral_indicator_one hU]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    classical
    simp only [Set.indicator_apply, Set.mem_iUnion, Pi.one_apply]
    by_cases h0 : occurrenceCount B ω = 0
    · rw [if_pos h0, if_neg]
      rintro ⟨i, hi⟩
      unfold occurrenceCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ i) hi
    · rw [if_neg h0, if_pos]
      unfold occurrenceCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      push Not at h0
      obtain ⟨i, _, hi⟩ := h0
      exact ⟨i, hi⟩

theorem data_distribution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (B : Fin r → Set Ω) (hB : ∀ i, MeasurableSet (B i)) :
    (fun i : Fin r => μ.real {ω | occurrenceCount B ω = (i : ℕ) + 1}) ∈
      lpFeasible r (binomialMoment μ B 1) (binomialMoment μ B 2) ∧
      ∑ i : Fin r, μ.real {ω | occurrenceCount B ω = (i : ℕ) + 1} = μ.real (⋃ i, B i) := by
  refine ⟨⟨?_, ?_, fun i => measureReal_nonneg⟩, ?_⟩
  · rw [L1_moment μ B hB 1, L1_integral μ B hB (fun m => (m.choose 1 : ℝ)) (by simp)]
    simp
  · rw [L1_moment μ B hB 2, L1_integral μ B hB (fun m => (m.choose 2 : ℝ)) (by simp)]
  · have h := L1_integral μ B hB (fun m => if m = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, if_false, one_mul] at h
    rw [← h]
    have hU : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hB
    rw [← integral_indicator_one hU]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    classical
    simp only [Set.indicator_apply, Set.mem_iUnion, Pi.one_apply]
    by_cases h0 : occurrenceCount B ω = 0
    · rw [if_pos h0, if_neg]
      rintro ⟨i, hi⟩
      unfold occurrenceCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ i) hi
    · rw [if_neg h0, if_pos]
      unfold occurrenceCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      push Not at h0
      obtain ⟨i, _, hi⟩ := h0
      exact ⟨i, hi⟩


end Round3Kall

open MeasureTheory KallMayerSLP.Bonferroni Round3Kall


theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (B : Fin r → Set Ω) (hB : ∀ i, MeasurableSet (B i)) :
    (lpFeasible r (binomialMoment μ B 1) (binomialMoment μ B 2)).Nonempty ∧
      Bornology.IsBounded (lpFeasible r (binomialMoment μ B 1) (binomialMoment μ B 2)) := by
  obtain ⟨v₀, hv₀, _⟩ := data_feasible μ B hB
  refine ⟨⟨v₀, hv₀⟩, Bornology.forall_isBounded_image_eval_iff.mp ?_⟩
  intro i
  apply (Metric.isBounded_Icc (0 : ℝ) (binomialMoment μ B 1)).subset
  rintro y ⟨v, hv, rfl⟩
  refine ⟨hv.2.2 i, ?_⟩
  have hterm : ((i : ℕ) + 1 : ℝ) * v i ≤ binomialMoment μ B 1 := by
    rw [← hv.1]
    exact Finset.single_le_sum (fun (j : Fin r) _ =>
      mul_nonneg (add_nonneg (Nat.cast_nonneg (j : ℕ)) zero_le_one) (hv.2.2 j))
      (Finset.mem_univ i)
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hvi := hv.2.2 i
  dsimp only [Function.eval]
  exact (le_trans (by
    calc
      v i = 1 * v i := (one_mul _).symm
      _ ≤ ((i : ℕ) + 1 : ℝ) * v i :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hi) hvi) hterm)
