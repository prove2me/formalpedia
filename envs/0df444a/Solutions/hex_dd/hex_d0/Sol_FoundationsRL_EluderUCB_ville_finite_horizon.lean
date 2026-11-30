-- Prove2me | solution 1 for FoundationsRL.EluderUCB.ville_finite_horizon
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:33.945152+00:00
-- url     : https://prove2.me/submissions/55bad316-8924-499b-87b4-dd3d7145eeb6

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ) (T : ℕ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ t ∈ Finset.Icc 1 T, Measurable[𝓗 t] (Z t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ G : Ω → ℝ≥0∞, Measurable[𝓗 (t - 1)] G →
      ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (Z t ω)) ∂P ≤ ∫⁻ ω, G ω ∂P)
    (c : ℝ) :
    P {ω | ∃ τ ∈ Finset.Icc 1 (T + 1), c ≤ ∑ t ∈ Finset.Ico 1 τ, Z t ω} ≤
      ENNReal.ofReal (Real.exp (-c)) := by
  classical
  set S : ℕ → Ω → ℝ := fun τ ω => ∑ t ∈ Finset.Ico 1 τ, Z t ω with hSdef
  set W : ℕ → Ω → Prop := fun t ω => ∀ s ∈ Finset.Icc 1 t, S s ω < c with hWdef
  -- measurability helpers
  have hZm : ∀ t m, 1 ≤ t → t ≤ m → m ≤ T → Measurable[𝓗 m] (Z t) := by
    intro t m h1 h2 h3
    exact (hZ t (Finset.mem_Icc.2 ⟨h1, h2.trans h3⟩)).mono (𝓗.mono h2) le_rfl
  have hSm : ∀ s m, s ≤ m + 1 → m ≤ T → Measurable[𝓗 m] (S s) := by
    intro s m h1 h2
    simp only [hSdef]
    refine Finset.measurable_sum (Finset.Ico 1 s) (fun t ht => ?_)
    rw [Finset.mem_Ico] at ht
    exact hZm t m ht.1 (by omega) h2
  have hWm : ∀ t m, t ≤ m + 1 → m ≤ T → MeasurableSet[𝓗 m] {ω | W t ω} := by
    intro t m h1 h2
    have : {ω | W t ω} = ⋂ s ∈ Finset.Icc 1 t, {ω | S s ω < c} := by
      ext ω; simp [hWdef]
    rw [this]
    refine Finset.measurableSet_biInter _ (fun s hs => ?_)
    rw [Finset.mem_Icc] at hs
    exact measurableSet_lt (hSm s m (by omega) h2) measurable_const
  set Q : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Icc 1 n, if W t ω then Z t ω else 0)) with hQdef
  have hQm : ∀ n, n ≤ T → Measurable[𝓗 n] (Q n) := by
    intro n hn
    simp only [hQdef]
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine Finset.measurable_sum (Finset.Icc 1 n) (fun t ht => ?_)
    rw [Finset.mem_Icc] at ht
    exact Measurable.ite (hWm t n (by omega) hn) (hZm t n ht.1 ht.2 hn) measurable_const
  -- induction
  have hind : ∀ n, n ≤ T → ∫⁻ ω, Q n ω ∂P ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; simp [hQdef]
    | succ n ih =>
      intro hn
      have hn' : n ≤ T := by omega
      set A : Set Ω := {ω | W (n + 1) ω} with hA
      have hAm : MeasurableSet[𝓗 n] A := hWm (n + 1) n le_rfl hn'
      have hAm' : MeasurableSet A := 𝓗.le n _ hAm
      have hGm : Measurable[𝓗 n] (Q n) := hQm n hn'
      have hGm' : Measurable (Q n) := hGm.mono (𝓗.le n) le_rfl
      have hpt : ∀ ω, Q (n + 1) ω = A.indicator (Q n) ω * ENNReal.ofReal (Real.exp (Z (n + 1) ω))
          + Aᶜ.indicator (Q n) ω := by
        intro ω
        simp only [hQdef]
        rw [Finset.sum_Icc_succ_top (by omega), Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        by_cases h : ω ∈ A
        · have h' : W (n + 1) ω := h
          simp [Set.indicator, h, h']
        · have h' : ¬ W (n + 1) ω := h
          simp [Set.indicator, h, h']
      calc ∫⁻ ω, Q (n + 1) ω ∂P
          = ∫⁻ ω, (A.indicator (Q n) ω * ENNReal.ofReal (Real.exp (Z (n + 1) ω))
              + Aᶜ.indicator (Q n) ω) ∂P := by
            congr 1; funext ω; exact hpt ω
        _ = ∫⁻ ω, A.indicator (Q n) ω * ENNReal.ofReal (Real.exp (Z (n + 1) ω)) ∂P
              + ∫⁻ ω, Aᶜ.indicator (Q n) ω ∂P :=
            lintegral_add_right _ (hGm'.indicator hAm'.compl)
        _ ≤ ∫⁻ ω, A.indicator (Q n) ω ∂P + ∫⁻ ω, Aᶜ.indicator (Q n) ω ∂P := by
            have := hstep (n + 1) (Finset.mem_Icc.2 ⟨by omega, hn⟩) (A.indicator (Q n))
              (by simpa using hGm.indicator hAm)
            exact add_le_add_left this _
        _ = ∫⁻ ω, Q n ω ∂P := by
            rw [lintegral_indicator hAm', lintegral_indicator hAm'.compl,
              lintegral_add_compl _ hAm']
        _ ≤ 1 := ih hn'
  -- the event is contained in {exp c ≤ Q T}
  have hsub : {ω | ∃ τ ∈ Finset.Icc 1 (T + 1), c ≤ ∑ t ∈ Finset.Ico 1 τ, Z t ω} ⊆
      {ω | ENNReal.ofReal (Real.exp c) ≤ Q T ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hex : ∃ τ, τ ∈ Finset.Icc 1 (T + 1) ∧ c ≤ S τ ω := hω
    let τ := Nat.find hex
    have hτ : τ ∈ Finset.Icc 1 (T + 1) ∧ c ≤ S τ ω := Nat.find_spec hex
    have hmin : ∀ s < τ, ¬ (s ∈ Finset.Icc 1 (T + 1) ∧ c ≤ S s ω) :=
      fun s hs => Nat.find_min hex hs
    have hτ1 := Finset.mem_Icc.1 hτ.1
    have hfilt : (Finset.Icc 1 T).filter (fun t => W t ω) = Finset.Ico 1 τ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hW⟩
        refine ⟨h1, ?_⟩
        by_contra hlt
        push Not at hlt
        have := hW τ (Finset.mem_Icc.2 ⟨hτ1.1, hlt⟩)
        linarith [hτ.2]
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, by omega⟩, ?_⟩
        intro s hs
        rw [Finset.mem_Icc] at hs
        have := hmin s (by omega)
        by_contra hc
        push Not at hc
        exact this ⟨Finset.mem_Icc.2 ⟨hs.1, by omega⟩, hc⟩
    have hsum : (∑ t ∈ Finset.Icc 1 T, if W t ω then Z t ω else 0) = S τ ω := by
      rw [← Finset.sum_filter, hfilt]
    simp only [hQdef]
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hτ.2)
  have hQTm : Measurable (Q T) := (hQm T le_rfl).mono (𝓗.le T) le_rfl
  have hpos : ENNReal.ofReal (Real.exp c) ≠ 0 := by
    simp [Real.exp_pos]
  calc P {ω | ∃ τ ∈ Finset.Icc 1 (T + 1), c ≤ ∑ t ∈ Finset.Ico 1 τ, Z t ω}
      ≤ P {ω | ENNReal.ofReal (Real.exp c) ≤ Q T ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, Q T ω ∂P) / ENNReal.ofReal (Real.exp c) :=
        meas_ge_le_lintegral_div hQTm.aemeasurable hpos ENNReal.ofReal_ne_top
    _ ≤ 1 / ENNReal.ofReal (Real.exp c) := by gcongr; exact hind T le_rfl
    _ = ENNReal.ofReal (Real.exp (-c)) := by
        rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos c), one_div]
