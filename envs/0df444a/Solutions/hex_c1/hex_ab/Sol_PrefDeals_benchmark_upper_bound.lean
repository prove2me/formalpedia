-- Prove2me | solution 1 for PrefDeals.benchmark_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:24:13.153533+00:00
-- url     : https://prove2.me/submissions/c19ddbf7-589d-492d-9934-b1b692d80da1

import Mathlib
import Definitions.hex_c2.hex_54.Def_PrefDeals_optRevenue
import Definitions.hex_9b.hex_7d.Def_PrefDeals_vmax

open MeasureTheory

namespace PrefDeals

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
lemma bub_nu_mem (M : ValuationModel P n) (j : Fin n) :
    ∀ᵐ ω ∂P, M.nu j ω ∈ Set.Icc (M.nuLo j) (M.nuHi j) := by
  have h : ∀ᵐ x ∂(P.map (M.nu j)), x ∈ Set.Icc (M.nuLo j) (M.nuHi j) := by
    rw [M.law_nu j, ae_withDensity_iff (M.measurable_dens j).ennreal_ofReal]
    refine Filter.Eventually.of_forall fun x hx => ?_
    by_contra hc
    exact hx (by simp [M.dens_zero j x hc])
  exact (ae_map_iff (M.measurable_nu j).aemeasurable measurableSet_Icc).mp h

omit [IsProbabilityMeasure P] in
lemma bub_measurable_v (M : ValuationModel P n) (j : Fin n) : Measurable (M.v j) :=
  M.measurable_eta0.add (M.measurable_nu j)

lemma bub_v_bounds (M : ValuationModel P n) :
    ∀ᵐ ω ∂P, ∀ j, 0 ≤ M.v j ω ∧ M.v j ω ≤ M.etaHi + M.nuHi j := by
  rw [ae_all_iff]
  intro j
  filter_upwards [bub_nu_mem M j, M.eta0_mem] with ω h1 h2
  simp only [ValuationModel.v]
  constructor
  · linarith [h1.1, h2.1, M.nuLo_nonneg j, M.etaLo_nonneg]
  · linarith [h1.2, h2.2]

lemma bub_integrable_v (M : ValuationModel P n) (j : Fin n) : Integrable (M.v j) P := by
  refine Integrable.of_bound (bub_measurable_v M j).aestronglyMeasurable
    (M.etaHi + M.nuHi j) ?_
  filter_upwards [bub_v_bounds M] with ω h
  rw [Real.norm_eq_abs, abs_of_nonneg (h j).1]
  exact (h j).2

omit [IsProbabilityMeasure P] in
lemma bub_v_le_vmax (M : ValuationModel P n) (j : Fin n) (ω : Ω) :
    M.v j ω ≤ vmax M Finset.univ ω := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [vmax, hne, dite_true]
  exact Finset.le_sup' (fun k => M.v k ω) (Finset.mem_univ j)

lemma bub_vmax_nonneg (M : ValuationModel P n) :
    ∀ᵐ ω ∂P, 0 ≤ vmax M Finset.univ ω := by
  filter_upwards [bub_v_bounds M] with ω h
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨j, -⟩ := hne
    exact (h j).1.trans (bub_v_le_vmax M j ω)
  · simp [vmax, hne]

lemma bub_integrable_vmax (M : ValuationModel P n) :
    Integrable (vmax M Finset.univ) P := by
  have hmeas : Measurable (vmax M Finset.univ) := by
    unfold vmax
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · simp only [hne, dite_true]
      have h := Finset.measurable_sup' hne (f := fun k => M.v k) fun k _ => bub_measurable_v M k
      convert h using 1
      ext ω
      rw [Finset.sup'_apply]
    · simp only [hne, dite_false]
      exact measurable_const
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => bub_integrable_v M j)
    hmeas.aestronglyMeasurable ?_
  filter_upwards [bub_v_bounds M, bub_vmax_nonneg M] with ω h h0
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · simp only [vmax, hne, dite_true]
    exact Finset.sup'_le _ _ fun k hk =>
      Finset.single_le_sum (fun i _ => (h i).1) hk
  · simp only [vmax, hne, dite_false]
    exact Finset.sum_nonneg fun i _ => (h i).1

lemma bub_step (M : ValuationModel P n) (j : Fin n) (d : Deal Ω) (U : Set Ω)
    (hU : MeasurableSet U) (hd : MeasurableSet d.impressions) :
    MeasurableSet (boughtSet M j d U) ∧ boughtSet M j d U ⊆ U ∧
      d.price * P.real (boughtSet M j d U) ≤
        ∫ ω in boughtSet M j d U, vmax M Finset.univ ω ∂P := by
  unfold boughtSet
  dsimp only
  generalize (if d.minFrac = 0 ∨ P (d.impressions ∩ U) = 0 then d.price else min d.price
    (sSup {x : ℝ | d.minFrac * P.real (d.impressions ∩ U) ≤
      P.real (d.impressions ∩ U ∩ {ω | x ≤ M.v j ω})})) = t
  set B := d.impressions ∩ U ∩ {ω | t ≤ M.v j ω} with hBdef
  have hB : MeasurableSet B :=
    (hd.inter hU).inter (measurableSet_le measurable_const (bub_measurable_v M j))
  have hBU : B ⊆ U := fun ω h => h.1.2
  split_ifs with h
  · refine ⟨hB, hBU, ?_⟩
    rw [integral_sub (bub_integrable_v M j).integrableOn (integrable_const _),
      setIntegral_const, smul_eq_mul] at h
    calc d.price * P.real B ≤ ∫ ω in B, M.v j ω ∂P := by linarith
      _ ≤ ∫ ω in B, vmax M Finset.univ ω ∂P :=
        setIntegral_mono (bub_integrable_v M j).integrableOn
          (bub_integrable_vmax M).integrableOn (bub_v_le_vmax M j)
  · refine ⟨MeasurableSet.empty, Set.empty_subset _, ?_⟩
    simp

lemma bub_revenueFrom (M : ValuationModel P n) :
    ∀ (l : List (Fin n × Deal Ω)), (∀ p ∈ l, MeasurableSet p.2.impressions) →
      ∀ U : Set Ω, MeasurableSet U → revenueFrom M l U ≤ ∫ ω in U, vmax M Finset.univ ω ∂P
  | [], _, U, _ => by
    simp only [revenueFrom]
    exact setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae (bub_vmax_nonneg M))
  | (j, d) :: rest, hl, U, hU => by
    simp only [revenueFrom]
    obtain ⟨hB, hBU, hle⟩ := bub_step M j d U hU (hl (j, d) (List.mem_cons_self ..))
    have ih := bub_revenueFrom M rest (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      (U \ boughtSet M j d U) (hU.diff hB)
    have hsplit := setIntegral_union (μ := P) (f := vmax M Finset.univ)
      (s := U \ boughtSet M j d U) (t := boughtSet M j d U)
      Set.disjoint_sdiff_left hB (bub_integrable_vmax M).integrableOn
      (bub_integrable_vmax M).integrableOn
    rw [Set.sdiff_union_of_subset hBU] at hsplit
    linarith

end PrefDeals

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ} (M : PrefDeals.ValuationModel P n) :
    (∀ seq : List (Fin n × PrefDeals.Deal Ω), PrefDeals.IsPrioritySequence seq →
        PrefDeals.dealRevenue M seq ≤ ∫ ω, PrefDeals.vmax M Finset.univ ω ∂P) ∧
      BddAbove (PrefDeals.dealRevenue M '' {seq | PrefDeals.IsPrioritySequence seq}) ∧
      PrefDeals.optRevenue M ≤ ∫ ω, PrefDeals.vmax M Finset.univ ω ∂P := by
  have h1 : ∀ seq : List (Fin n × PrefDeals.Deal Ω), PrefDeals.IsPrioritySequence seq →
      PrefDeals.dealRevenue M seq ≤ ∫ ω, PrefDeals.vmax M Finset.univ ω ∂P := by
    intro seq hseq
    have := PrefDeals.bub_revenueFrom M seq (fun p hp => (hseq.2 p hp).2.2) Set.univ
      MeasurableSet.univ
    rwa [MeasureTheory.Measure.restrict_univ] at this
  have h2 : BddAbove (PrefDeals.dealRevenue M '' {seq | PrefDeals.IsPrioritySequence seq}) := by
    refine ⟨∫ ω, PrefDeals.vmax M Finset.univ ω ∂P, ?_⟩
    rintro _ ⟨seq, hseq, rfl⟩
    exact h1 seq hseq
  refine ⟨h1, h2, ?_⟩
  refine csSup_le ⟨_, [], ⟨by simp, by simp⟩, rfl⟩ ?_
  rintro _ ⟨seq, hseq, rfl⟩
  exact h1 seq hseq
