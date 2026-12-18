-- Prove2me | solution 1 for DaycareSiblings.processing_rule_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:26.956304+00:00
-- url     : https://prove2.me/submissions/393bc7f9-7a6c-4bc0-bd54-5ee7daacb87d

import Mathlib
import Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility
import Definitions.hex_df.hex_8c.Def_DaycareSiblings_UtilityModel
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports
import Theorems.hex_65.hex_64.Thm_DaycareSiblings_strict_preferences_ae

open MeasureTheory ProbabilityTheory DaycareSiblings Filter Topology

/-- A law with distribution function `exp(-e^{-x})` has no atoms. -/
lemma stdGumbel_singleton {μ : Measure ℝ} (h : IsStdGumbel μ) (x : ℝ) : μ {x} = 0 := by
  have := h.1
  set F : ℝ → ℝ := fun y => Real.exp (-Real.exp (-y)) with hF
  have hbound : ∀ η : ℝ, 0 < η → μ {x} ≤ ENNReal.ofReal (F x - F (x - η)) := by
    intro η hη
    have hsub : ({x} : Set ℝ) ⊆ Set.Iic x \ Set.Iic (x - η) := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp only [Set.mem_sdiff, Set.mem_Iic, le_refl, true_and, not_le]
      linarith
    calc μ {x} ≤ μ (Set.Iic x \ Set.Iic (x - η)) := measure_mono hsub
      _ = μ (Set.Iic x) - μ (Set.Iic (x - η)) :=
          measure_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic.nullMeasurableSet
            (measure_ne_top _ _)
      _ = ENNReal.ofReal (F x) - ENNReal.ofReal (F (x - η)) := by rw [h.2, h.2]
      _ = ENNReal.ofReal (F x - F (x - η)) := by
          rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  have hcont : Continuous (fun η : ℝ => ENNReal.ofReal (F x - F (x - η))) := by
    simp only [hF]
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (F x - F (x - η))) (𝓝[>] 0) (𝓝 0) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  have : μ {x} ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hbound η hη
  exact le_antisymm this bot_le

/-- Two standard Gumbel laws coincide. -/
lemma stdGumbel_eq {μ ν : Measure ℝ} (hμ : IsStdGumbel μ) (hν : IsStdGumbel ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  exact Measure.ext_of_Iic μ ν (fun x => by rw [hμ.2, hν.2])

theorem solution {Ω D : Type*} [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    {k : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Params D k) (E : Environment D) (fam : TwoChildFamily D k E) (licensed : Set D)
    (ν : Ω → Fin 2 → ℝ) (hνmeas : Measurable ν) (hνlaw : P.map ν = stdNormal2)
    (ε : D × D → Ω → ℝ) (hε : IsIIDStdGumbel P ε)
    (hνε : IndepFun ν (fun ω δ => ε δ ω) P)
    (L₁ L₂ : Ω → List D) (m : Ω → ProcessingRule)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hm : Measurable m)
    (hROL : ∀ ω, IsROL licensed (L₁ ω) ∧ IsROL licensed (L₂ ω))
    (hA2 : ∀ ω, Assumption2 (familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω))
      (fam.child₁.current, fam.child₂.current) (L₁ ω) (L₂ ω) (m ω))
    (d d' : D) (hdd' : d ≠ d') :
    (((fam.child₁.current, fam.child₂.current) ≠ (d, d') ∨ d ∉ licensed ∨ d' ∉ licensed) →
      P {ω | jointIndicator (m ω) = 1 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω} ≤
        P {ω | familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (d, d') <
          familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (fam.child₁.current, fam.child₂.current)}) ∧
    P {ω | familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (d, d') <
        familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (fam.child₁.current, fam.child₂.current)} ≤
      1 - P {ω | jointIndicator (m ω) = 0 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω} := by
  set cur : D × D := (fam.child₁.current, fam.child₂.current) with hcur
  set U : Ω → D × D → ℝ := fun ω => familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) with hU
  refine ⟨fun hcase => ?_, ?_⟩
  · -- lower bound
    rcases hcase with hne | hlic
    · -- ties between distinct tuples are null (footnote 16)
      set μ0 := P.map (ε (d, d'))
      have : NullSingletonClass μ0 := ⟨fun x => stdGumbel_singleton (hε.2.2 _) x⟩
      have hV : ∀ t : D × D, Measurable (fun s : Fin 2 → ℝ => systematicUtility2 θ E fam s t) := by
        intro t
        unfold systematicUtility2 childUtility
        split_ifs <;> fun_prop
      have hinj := DaycareSiblings.strict_preferences_ae P μ0 ε hε.1 hε.2.1
        (fun t => stdGumbel_eq (hε.2.2 t) (hε.2.2 _)) ν hνmeas hνε
        (fun s t => systematicUtility2 θ E fam s t) hV
      have htie : P {ω | U ω (d, d') = U ω cur} = 0 := by
        have hae : ∀ᵐ ω ∂P, ¬ (U ω (d, d') = U ω cur) := by
          filter_upwards [hinj] with ω hω heq
          exact hne (hω (a₁ := (d, d')) (a₂ := cur) heq).symm
        simpa using ae_iff.mp hae
      calc P {ω | jointIndicator (m ω) = 1 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω}
          ≤ P ({ω | U ω (d, d') < U ω cur} ∪ {ω | U ω (d, d') = U ω cur}) := by
            apply measure_mono
            intro ω hω
            have h := ((hA2 ω) d d' hdd' hω.2.1 hω.2.2.1 hω.2.2.2).1 hω.1
            rcases lt_or_eq_of_le h with h | h
            · exact Or.inl h
            · exact Or.inr h
        _ ≤ P {ω | U ω (d, d') < U ω cur} + P {ω | U ω (d, d') = U ω cur} := measure_union_le _ _
        _ = P {ω | U ω (d, d') < U ω cur} := by rw [htie, add_zero]
    · -- the report event is empty: ROLs only list licensed facilities
      have hempty : {ω | jointIndicator (m ω) = 1 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω} = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hω
        rcases hlic with h | h
        · exact h ((hROL ω).1.2.1 d hω.2.1)
        · exact h ((hROL ω).2.2.1 d' hω.2.2.2)
      rw [hempty, measure_empty]
      exact bot_le
  · -- upper bound
    set J := {ω | jointIndicator (m ω) = 0 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω} with hJ
    have hJm : MeasurableSet J := by
      have h1 : MeasurableSet {ω | jointIndicator (m ω) = 0} := by
        have : {ω | jointIndicator (m ω) = 0} =
            (fun ω => (m ω).1) ⁻¹' {x : JointSplit | (if x = JointSplit.joint then 1 else 0) = 0} :=
          rfl
        rw [this]
        exact (measurable_fst.comp hm) (MeasurableSpace.measurableSet_top)
      have h2 : MeasurableSet {ω | d ∈ L₁ ω} := hL₁ (MeasurableSpace.measurableSet_top)
      have h3 : MeasurableSet {ω | d ∈ L₂ ω} := hL₂ (MeasurableSpace.measurableSet_top)
      have h4 : MeasurableSet {ω | d' ∈ L₂ ω} := hL₂ (MeasurableSpace.measurableSet_top)
      exact h1.inter (h2.inter (h3.inter h4))
    calc P {ω | U ω (d, d') < U ω cur} ≤ P Jᶜ := by
          apply measure_mono
          intro ω hω hωJ
          have h := ((hA2 ω) d d' hdd' hωJ.2.1 hωJ.2.2.1 hωJ.2.2.2).2 hωJ.1
          exact absurd hω (not_lt.2 h)
      _ = 1 - P J := prob_compl_eq_one_sub hJm
