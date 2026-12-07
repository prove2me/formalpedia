-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.pathMarkov_transfer
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:00:34.464124+00:00
-- url     : https://prove2.me/submissions/029058c1-be65-4746-8175-54ad2624053c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_58.hex_0a.Def_Kyprianou_Ch10_SBorelTC
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal symmDiff

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a})
    (hD2 : ∀ t : Kyprianou.Ch10.Time, Measurable (Y'.process t))
    (hLaw : ∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x)
    (hE : ∀ x : Kyprianou.Ch10.Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N)
    (hKern : ∀ (t : Kyprianou.Ch10.Time) (m : Kyprianou.Ch10.Mass),
      Kyprianou.Ch10.extendedTransition Y' t m =
        Kyprianou.Ch10.extendedTransition Y t m)
    (hMarkov : Kyprianou.Ch10.HasPathMarkov Y) :
    Kyprianou.Ch10.HasPathMarkov Y' := by
  -- `hS` is carried for the assembly; F4's proof does not use it.
  have _hS := hS
  intro s t x A B hA hB
  haveI : IsProbabilityMeasure (Y.law x) := Y.probability x
  haveI : IsProbabilityMeasure (Y'.law x) := Y'.probability x
  obtain ⟨N, hNmeas, hNnull, hDsub⟩ := hE x
  -- Full path agreement off `N`: if the paths differed at any time, `ω`
  -- would lie in the disagreement set, hence in `N`.
  have hagree : ∀ ω : Ω, ω ∉ N → ∀ u : Kyprianou.Ch10.Time,
      Y'.process u ω = Y.process u ω := by
    intro ω hω u
    by_contra hne
    exact hω (hDsub ⟨u, hne⟩)
  -- (1) COMAP STEP: unpack `A` as a preimage under the restricted path map.
  obtain ⟨E, hEmeas, hAE⟩ :
      ∃ E : Set ({t : Kyprianou.Ch10.Time // t ≤ s} → Kyprianou.Ch10.Mass),
        MeasurableSet E ∧
          (fun ω : Ω => fun t : {t : Kyprianou.Ch10.Time // t ≤ s} =>
            Y'.process t.1 ω) ⁻¹' E = A :=
    MeasurableSpace.measurableSet_comap.mp hA
  -- Companion event for `Y`, same `E`.
  set A' : Set Ω := (fun ω : Ω => fun t : {t : Kyprianou.Ch10.Time // t ≤ s} =>
    Y.process t.1 ω) ⁻¹' E with hA'def
  have hA'markov : @MeasurableSet Ω (Kyprianou.Ch10.naturalPast Y s) A' := by
    rw [hA'def]
    show @MeasurableSet Ω (MeasurableSpace.comap
      (fun ω : Ω => fun t : {t : Kyprianou.Ch10.Time // t ≤ s} =>
        Y.process t.1 ω) inferInstance) _
    exact MeasurableSpace.measurableSet_comap.mpr ⟨E, hEmeas, rfl⟩
  -- Both path maps are measurable w.r.t. the RAW σ-algebra (coordinates are).
  have hΨ'meas : Measurable (fun ω : Ω => fun t : {t : Kyprianou.Ch10.Time // t ≤ s} =>
      Y'.process t.1 ω) :=
    measurable_pi_lambda
      (fun ω : Ω => fun t : {t : Kyprianou.Ch10.Time // t ≤ s} => Y'.process t.1 ω)
      fun u => Y'.measurable_coordinate u.1
  have hΨmeas : Measurable (fun ω : Ω => fun t : {t : Kyprianou.Ch10.Time // t ≤ s} =>
      Y.process t.1 ω) :=
    measurable_pi_lambda
      (fun ω : Ω => fun t : {t : Kyprianou.Ch10.Time // t ≤ s} => Y.process t.1 ω)
      fun u => Y.measurable_coordinate u.1
  have hAraw : MeasurableSet A := by
    rw [← hAE]
    exact hΨ'meas hEmeas
  have hA'raw : MeasurableSet A' := by
    rw [hA'def]
    exact hΨmeas hEmeas
  -- (2) SYMMETRIC-DIFFERENCE STEP.
  -- Off `N` the restricted path maps agree, so membership in `A` and `A'` agree.
  have hmem : ∀ ω : Ω, ω ∉ N → (ω ∈ A ↔ ω ∈ A') := by
    intro ω hω
    have hΨ : (fun t : {t : Kyprianou.Ch10.Time // t ≤ s} => Y'.process t.1 ω)
        = fun t : {t : Kyprianou.Ch10.Time // t ≤ s} => Y.process t.1 ω :=
      funext fun u => hagree ω hω u.1
    rw [← hAE, hA'def]
    simp only [Set.mem_preimage]
    rw [hΨ]
  have hsub : A ∆ A' ⊆ N := by
    intro ω hω
    by_contra hωN
    rw [Set.mem_symmDiff] at hω
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ((hmem ω hωN).mp h1)
    · exact h2 ((hmem ω hωN).mpr h1)
  have hF'meas : MeasurableSet {ω : Ω | Y'.process (s + t) ω ∈ B} :=
    (Y'.measurable_coordinate (s + t)) hB
  have hFmeas : MeasurableSet {ω : Ω | Y.process (s + t) ω ∈ B} :=
    (Y.measurable_coordinate (s + t)) hB
  -- The two intersections differ only inside `N`, so their measures agree.
  have hmeas_eq : Y.law x (A ∩ {ω : Ω | Y'.process (s + t) ω ∈ B}) =
      Y.law x (A' ∩ {ω : Ω | Y.process (s + t) ω ∈ B}) := by
    apply le_antisymm
    · calc Y.law x (A ∩ {ω : Ω | Y'.process (s + t) ω ∈ B})
          ≤ Y.law x ((A' ∩ {ω : Ω | Y.process (s + t) ω ∈ B}) ∪ N) := by
            apply measure_mono
            intro ω hω
            by_cases hωN : ω ∈ N
            · exact Or.inr hωN
            · refine Or.inl ⟨(hmem ω hωN).mp hω.1, ?_⟩
              have h2 : Y'.process (s + t) ω ∈ B := hω.2
              rw [hagree ω hωN (s + t)] at h2
              exact h2
        _ ≤ Y.law x (A' ∩ {ω : Ω | Y.process (s + t) ω ∈ B}) + Y.law x N :=
            measure_union_le _ _
        _ = Y.law x (A' ∩ {ω : Ω | Y.process (s + t) ω ∈ B}) := by
            rw [hNnull, add_zero]
    · calc Y.law x (A' ∩ {ω : Ω | Y.process (s + t) ω ∈ B})
          ≤ Y.law x ((A ∩ {ω : Ω | Y'.process (s + t) ω ∈ B}) ∪ N) := by
            apply measure_mono
            intro ω hω
            by_cases hωN : ω ∈ N
            · exact Or.inr hωN
            · refine Or.inl ⟨(hmem ω hωN).mpr hω.1, ?_⟩
              have h2 : Y.process (s + t) ω ∈ B := hω.2
              rw [← hagree ω hωN (s + t)] at h2
              exact h2
        _ ≤ Y.law x (A ∩ {ω : Ω | Y'.process (s + t) ω ∈ B}) + Y.law x N :=
            measure_union_le _ _
        _ = Y.law x (A ∩ {ω : Ω | Y'.process (s + t) ω ∈ B}) := by
            rw [hNnull, add_zero]
  -- (3) KERNEL-AGREEMENT STEP: the two lintegrals agree.
  have hMarkov' := hMarkov s t x A' B hA'markov hB
  have hint : (∫⁻ ω in A, Kyprianou.Ch10.extendedTransition Y t (Y'.process s ω) B
        ∂ Y.law x)
      = ∫⁻ ω in A', Kyprianou.Ch10.extendedTransition Y t (Y.process s ω) B
        ∂ Y.law x := by
    rw [← MeasureTheory.lintegral_indicator hAraw,
      ← MeasureTheory.lintegral_indicator hA'raw]
    apply lintegral_congr_ae
    refine (MeasureTheory.ae_iff).mpr ?_
    apply measure_mono_null _ hNnull
    intro ω hω
    by_contra hωN
    apply hω
    have hproc : Y'.process s ω = Y.process s ω := hagree ω hωN s
    by_cases hAω : ω ∈ A
    · have hA'ω : ω ∈ A' := (hmem ω hωN).mp hAω
      rw [Set.indicator_of_mem hAω, Set.indicator_of_mem hA'ω, hproc]
    · have hA'ω : ω ∉ A' := fun h => hAω ((hmem ω hωN).mpr h)
      rw [Set.indicator_of_notMem hAω, Set.indicator_of_notMem hA'ω]
  -- Chain: LHS (`Y'` law, `A`, future set) = `Y`-Markov on `A'` = RHS.
  calc Y'.law x (A ∩ {ω : Ω | Y'.process (s + t) ω ∈ B})
      = Y.law x (A ∩ {ω : Ω | Y'.process (s + t) ω ∈ B}) := by rw [hLaw x]
    _ = Y.law x (A' ∩ {ω : Ω | Y.process (s + t) ω ∈ B}) := hmeas_eq
    _ = ∫⁻ ω in A', Kyprianou.Ch10.extendedTransition Y t (Y.process s ω) B
          ∂ Y.law x := hMarkov'
    _ = ∫⁻ ω in A, Kyprianou.Ch10.extendedTransition Y t (Y'.process s ω) B
          ∂ Y.law x := hint.symm
    _ = ∫⁻ ω in A, Kyprianou.Ch10.extendedTransition Y' t (Y'.process s ω) B
          ∂ Y.law x := by simp only [hKern]
    _ = ∫⁻ ω in A, Kyprianou.Ch10.extendedTransition Y' t (Y'.process s ω) B
          ∂ Y'.law x := by rw [hLaw x]
