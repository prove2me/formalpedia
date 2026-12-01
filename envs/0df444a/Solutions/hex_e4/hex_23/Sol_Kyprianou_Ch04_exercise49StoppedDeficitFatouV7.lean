-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppedDeficitFatouV7
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T03:15:32.267628+00:00
-- url     : https://prove2.me/submissions/c0cd0c65-7578-4a93-8566-12e16297922b

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hmA : Measurable a) (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (τ' : ℕ → Ω → WithTop NNReal) (hτ' : ∀ k, IsStoppingTime F (τ' k))
    (hτ'ge : ∀ k w, τ w ≤ τ' k w)
    (hτ'lim : ∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w))) :
    (∀ A : Set ℝ, IsClosed A →
      Filter.limsup (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})) atTop
        ≤ (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A)
    ∧ (∀ A : Set ℝ, IsOpen A →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        ≤ Filter.liminf (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})) atTop) := by
  -- The set `{τ ≠ ⊤}` is measurable: it is a countable union of sublevel sets.
  have hD : MeasurableSet {w | τ w ≠ ⊤} := by
    have hDeq : {w | τ w ≠ ⊤}
        = ⋃ n : ℕ, {w | τ w ≤ ((n : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [mem_iUnion, mem_setOf_eq]
      constructor
      · intro hw
        obtain ⟨t, ht⟩ : ∃ t : NNReal, (t : WithTop NNReal) = τ w :=
          WithTop.ne_top_iff_exists.mp hw
        refine ⟨⌈t⌉₊, ?_⟩
        rw [← ht]
        exact_mod_cast Nat.le_ceil t
      · rintro ⟨n, hn⟩ htop
        rw [htop] at hn
        exact (lt_irrefl (⊤ : WithTop NNReal)) (lt_of_le_of_lt hn (WithTop.coe_lt_top _))
    rw [hDeq]
    exact MeasurableSet.iUnion (fun n => hτ.measurable' measurableSet_Iic)
  -- On `{τ ≠ ⊤}`, the stopped value at `τ` is `X (a w) w`.
  have htop : ∀ w ∈ {w | τ w ≠ ⊤}, (τ w).untopA = a w := by
    intro w hw
    rw [ha w hw, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hmeas : Measurable (stoppedValue X τ) :=
    (measurable_stoppedValue hProg hτ).mono hτ.measurableSpace_le le_rfl
  have hstop : ∀ w ∈ {w | τ w ≠ ⊤}, stoppedValue X τ w = X (a w) w := by
    intro w hw
    show X (τ w).untopA w = X (a w) w
    rw [htop w hw]
  have hI : AEMeasurable (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤}) := by
    apply AEMeasurable.congr (hmeas.neg.aemeasurable)
    rw [Filter.EventuallyEq, ae_restrict_iff' hD]
    exact Filter.Eventually.of_forall (fun w hw => by
      show -(stoppedValue X τ w) = -X (a w) w
      rw [hstop w hw])
  -- Evaluation of the limiting law.
  have hEq : (fun w => -X (a w) w)
      =ᵐ[P.restrict {w | τ w ≠ ⊤}] (- stoppedValue X τ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hD]
    exact Filter.Eventually.of_forall (fun w hw => by
      show -X (a w) w = -(stoppedValue X τ w)
      rw [hstop w hw])
  have hmap : ∀ A : Set ℝ, MeasurableSet A →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        = P ({w | τ w ≠ ⊤} ∩ {w | -X (a w) w ∈ A}) := by
    intro A hA
    have h1 : (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        = (P.restrict {w | τ w ≠ ⊤}) ((- stoppedValue X τ) ⁻¹' A) := by
      rw [Measure.map_congr hEq]
      exact Measure.map_apply hmeas.neg hA
    rw [h1, Measure.restrict_apply (hmeas.neg hA)]
    congr 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Pi.neg_apply]
    constructor
    · rintro ⟨hwA, hwD⟩
      exact ⟨hwD, by rwa [hstop w hwD] at hwA⟩
    · rintro ⟨hwD, hwA⟩
      exact ⟨by rwa [hstop w hwD], hwD⟩
  -- Eventually `τ' k w ≠ ⊤` on `{τ ≠ ⊤}`.
  have hne : ∀ w, τ w ≠ ⊤ → ∀ᶠ k in atTop, τ' k w ≠ ⊤ := by
    intro w hw
    have hmem : ∀ᶠ k in atTop, τ' k w ∈ Iio ((a w + 1 : NNReal) : WithTop NNReal) :=
      (hτ'lim w).eventually (isOpen_Iio.mem_nhds (by
        rw [ha w hw]
        show (a w : WithTop NNReal) < ((a w + 1 : NNReal) : WithTop NNReal)
        exact_mod_cast lt_add_one (a w)))
    filter_upwards [hmem] with k hk htopk
    rw [htopk] at hk
    exact (lt_irrefl (⊤ : WithTop NNReal) (lt_of_lt_of_le hk le_top)).elim
  -- Pointwise convergence of the deficits on `{τ ≠ ⊤}`, by right-continuity.
  have hconv : ∀ w, τ w ≠ ⊤ →
      Tendsto (fun k => -X (τ' k w).untopA w) atTop (𝓝 (-X (a w) w)) := by
    intro w hw
    have ht : Tendsto (fun k => (τ' k w).untopA) atTop (𝓝 (a w)) := by
      have h := (WithTop.tendsto_untopA hw).comp (hτ'lim w)
      rwa [htop w hw] at h
    have hev : ∀ᶠ k in atTop, (τ' k w).untopA ∈ Ici (a w) := by
      filter_upwards [hne w hw] with k hk
      exact (WithTop.le_untopA_iff hk).2 (ha w hw ▸ hτ'ge k w)
    have hcomp : Tendsto (fun k => X (τ' k w).untopA w) atTop (𝓝 (X (a w) w)) :=
      Filter.Tendsto.comp (hr w (a w))
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht hev)
    exact hcomp.neg
  -- Measurability of the level sets.
  have hEmeas : ∀ (k : ℕ) (A : Set ℝ), MeasurableSet A →
      MeasurableSet ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A}) := by
    intro k A hA
    have h1 : MeasurableSet {w | τ' k w ≠ ⊤} :=
      (hτ' k).measurable' (measurableSet_singleton ⊤).compl
    have h2 : Measurable (fun w => -X (τ' k w).untopA w) :=
      ((measurable_stoppedValue hProg (hτ' k)).mono
        (hτ' k).measurableSpace_le le_rfl).neg
    exact h1.inter (h2 hA)
  -- Set Fatou, liminf form.
  have hFatouInf : ∀ E : ℕ → Set Ω, (∀ k, MeasurableSet (E k)) →
      P (Filter.liminf E atTop) ≤ Filter.liminf (fun k => P (E k)) atTop := by
    intro E hE
    have hGmono : Monotone (fun n => ⋂ k ∈ Set.Ici n, E k) := by
      intro n m hnm
      exact Set.biInter_mono (Set.Ici_subset_Ici.mpr hnm) (fun _ _ => Set.Subset.rfl)
    have heq : Filter.liminf E atTop = ⋃ n, ⋂ k ∈ Set.Ici n, E k := by
      ext w
      rw [Filter.mem_liminf_iff_eventually_mem, Filter.eventually_atTop]
      constructor
      · rintro ⟨N, hN⟩
        exact Set.mem_iUnion.mpr ⟨N,
          Set.mem_iInter₂_of_mem (fun k hk => hN k (Set.mem_Ici.mp hk))⟩
      · intro hw
        obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hw
        refine ⟨N, fun k hk => ?_⟩
        have hN' : ∀ j, N ≤ j → w ∈ E j := by
          simpa only [Set.mem_iInter₂, Set.mem_Ici] using hN
        exact hN' k hk
    have hsub : ∀ n, P (⋂ k ∈ Set.Ici n, E k) ≤ ⨅ k ≥ n, P (E k) := by
      intro n
      refine le_iInf (fun k => le_iInf (fun hk => measure_mono ?_))
      intro w hw
      have hw' : ∀ j, n ≤ j → w ∈ E j := by
        simpa only [Set.mem_iInter₂, Set.mem_Ici] using hw
      exact hw' k hk
    calc P (Filter.liminf E atTop) = ⨆ n, P (⋂ k ∈ Set.Ici n, E k) := by
            rw [heq]; exact hGmono.measure_iUnion
      _ ≤ ⨆ n, ⨅ k ≥ n, P (E k) :=
            iSup_le (fun n => le_trans (hsub n) (le_iSup (fun n => ⨅ k ≥ n, P (E k)) n))
      _ = Filter.liminf (fun k => P (E k)) atTop :=
            Filter.liminf_eq_iSup_iInf_of_nat.symm
  -- Set Fatou, limsup form.
  have hFatouSup : ∀ E : ℕ → Set Ω, (∀ k, MeasurableSet (E k)) →
      Filter.limsup (fun k => P (E k)) atTop ≤ P (Filter.limsup E atTop) := by
    intro E hE
    have hHanti : Antitone (fun n => ⋃ k ∈ Set.Ici n, E k) := by
      intro n m hnm
      exact Set.biUnion_mono (Set.Ici_subset_Ici.mpr hnm) (fun _ _ => Set.Subset.rfl)
    have heq : Filter.limsup E atTop = ⋂ n, ⋃ k ∈ Set.Ici n, E k := by
      ext w
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
      constructor
      · intro hw
        rw [Set.mem_iInter]
        intro n
        obtain ⟨k, hk, hwk⟩ := hw n
        exact Set.mem_biUnion (Set.mem_Ici.mpr hk) hwk
      · intro hw n
        have hn := Set.mem_iInter.mp hw n
        rw [Set.mem_iUnion₂] at hn
        obtain ⟨k, hk, hwk⟩ := hn
        exact ⟨k, Set.mem_Ici.mp hk, hwk⟩
    have hsub : ∀ n, ⨆ k ≥ n, P (E k) ≤ P (⋃ k ∈ Set.Ici n, E k) := by
      intro n
      refine iSup_le (fun k => iSup_le (fun hk => measure_mono ?_))
      exact Set.subset_biUnion_of_mem (Set.mem_Ici.mpr hk)
    calc Filter.limsup (fun k => P (E k)) atTop
        = ⨅ n, ⨆ k ≥ n, P (E k) := Filter.limsup_eq_iInf_iSup_of_nat
      _ ≤ ⨅ n, P (⋃ k ∈ Set.Ici n, E k) :=
            le_iInf (fun n => le_trans (iInf_le (fun n => ⨆ k ≥ n, P (E k)) n) (hsub n))
      _ = P (Filter.limsup E atTop) := by
            rw [heq]
            exact (hHanti.measure_iInter
              (fun n => (MeasurableSet.biUnion (Set.Ici n).to_countable
                (fun k _ => hE k)).nullMeasurableSet)
              ⟨0, measure_ne_top P _⟩).symm
  constructor
  · -- Closed sets: the limsup bound.
    intro A hAclosed
    have hsub : Filter.limsup
          (fun k => {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A}) atTop
        ⊆ {w | τ w ≠ ⊤} ∩ {w | -X (a w) w ∈ A} := by
      intro w hw
      rw [Filter.mem_limsup_iff_frequently_mem] at hw
      have hwD : τ w ≠ ⊤ := by
        by_contra htopw
        have hall : ∀ k, τ' k w = ⊤ := fun k =>
          le_antisymm le_top (htopw ▸ hτ'ge k w)
        obtain ⟨k, hk⟩ := (hw.and_eventually (Filter.Eventually.of_forall hall)).exists
        exact hk.1.1 hk.2
      refine ⟨hwD, ?_⟩
      by_contra hnot
      have hev : ∀ᶠ k in atTop, -X (τ' k w).untopA w ∈ Aᶜ :=
        (hconv w hwD).eventually (hAclosed.isOpen_compl.mem_nhds hnot)
      obtain ⟨k, hk⟩ := ((hw.mono (fun k hk => hk.2)).and_eventually hev).exists
      exact hk.2 hk.1
    calc Filter.limsup (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})) atTop
        ≤ P (Filter.limsup
            (fun k => {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A}) atTop) :=
          hFatouSup _ (fun k => hEmeas k A hAclosed.measurableSet)
      _ ≤ P ({w | τ w ≠ ⊤} ∩ {w | -X (a w) w ∈ A}) := measure_mono hsub
      _ = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A :=
          (hmap A hAclosed.measurableSet).symm
  · -- Open sets: the liminf bound.
    intro A hAopen
    have hsub : {w | τ w ≠ ⊤} ∩ {w | -X (a w) w ∈ A}
        ⊆ Filter.liminf
          (fun k => {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A}) atTop := by
      intro w hw
      rw [Filter.mem_liminf_iff_eventually_mem]
      filter_upwards [hne w hw.1, (hconv w hw.1).eventually (hAopen.mem_nhds hw.2)]
        with k hk1 hk2
      exact ⟨hk1, hk2⟩
    calc (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        = P ({w | τ w ≠ ⊤} ∩ {w | -X (a w) w ∈ A}) := hmap A hAopen.measurableSet
      _ ≤ P (Filter.liminf
            (fun k => {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A}) atTop) :=
          measure_mono hsub
      _ ≤ Filter.liminf (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})) atTop :=
          hFatouInf _ (fun k => hEmeas k A hAopen.measurableSet)
