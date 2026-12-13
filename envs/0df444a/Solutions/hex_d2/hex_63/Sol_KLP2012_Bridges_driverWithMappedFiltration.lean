-- Prove2me | solution 1 for KLP2012.Bridges.driverWithMappedFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:19:21.277756+00:00
-- url     : https://prove2.me/submissions/48a2f5c5-ff2f-40c7-81ae-57e4ea528d67

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (f : Ω' → Ω) (h : MeasurePreserving f Q P) :
    ∃ (𝒢 : Filtration ℝ≥0 mΩ') (Y : SpectrallyNegativeLevy Q 𝒢),
      (∀ t, 𝒢 t = MeasurableSpace.comap f (𝓕 t)) ∧
      Y.X = (fun t ω => X.X t (f ω)) ∧
      Y.c=X.c ∧ Y.σ=X.σ ∧ Y.ν=X.ν := by
  let 𝒢 : Filtration ℝ≥0 mΩ' :=
    ⟨fun t => MeasurableSpace.comap f (𝓕 t),
      fun _ _ hst => MeasurableSpace.comap_mono (𝓕.mono hst),
      fun t => (MeasurableSpace.comap_mono (𝓕.le t)).trans h.measurable.comap_le⟩
  have H (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (𝓕.le t) le_rfl
  have hQ : IsProbabilityMeasure Q := by
    haveI : IsProbabilityMeasure P := X.isProbability
    refine ⟨?_⟩
    have hh := h.measure_preimage (MeasurableSet.univ (α := Ω)).nullMeasurableSet
    simpa only [preimage_univ,measure_univ] using hh
  let Y : SpectrallyNegativeLevy Q 𝒢 := {
    X := fun t ω => X.X t (f ω)
    c := X.c
    σ := X.σ
    ν := X.ν
    isProbability := hQ
    σ_nonneg := X.σ_nonneg
    ν_Ici := X.ν_Ici
    ν_integrable := X.ν_integrable
    X_zero := fun ω => X.X_zero (f ω)
    rightCont := fun ω t => X.rightCont (f ω) t
    leftLim := fun ω t => X.leftLim (f ω) t
    noPosJumps := fun ω t l => X.noPosJumps (f ω) t l
    adapted := by
      intro t
      change Measurable[MeasurableSpace.comap f (𝓕 t)] (X.X t ∘ f)
      exact (X.adapted t).comp (measurable_iff_comap_le.mpr le_rfl)
    indepIncrements := by
      intro s t hst
      apply (Indep_iff _ _ _).mpr
      intro A B hA hB
      let a (ω : Ω) := X.X t ω-X.X s ω
      have ha : Measurable a := (H t).sub (H s)
      obtain ⟨aS,haS,rfl⟩ := hA
      obtain ⟨B',hB',rfl⟩ := hB
      have hBm := 𝓕.le s _ hB'
      have hi := (Indep_iff _ _ _).mp (X.indepIncrements s t hst) (a ⁻¹' aS) B'
        ⟨aS,haS,rfl⟩ hB'
      change Q (f ⁻¹' (a ⁻¹' aS) ∩ f ⁻¹' B') =
        Q (f ⁻¹' (a ⁻¹' aS))*Q (f ⁻¹' B')
      rw [← preimage_inter,h.measure_preimage ((ha haS).inter hBm).nullMeasurableSet,
        h.measure_preimage (ha haS).nullMeasurableSet,h.measure_preimage hBm.nullMeasurableSet]
      exact hi
    stationaryIncrements := by
      intro s t hst
      let g (ω : Ω) := X.X t ω-X.X s ω
      have hg : Measurable g := (H t).sub (H s)
      refine ⟨(hg.comp h.measurable).aemeasurable,((H _).comp h.measurable).aemeasurable,?_⟩
      change Q.map (g ∘ f)=Q.map (X.X (t-s) ∘ f)
      rw [← Measure.map_map hg h.measurable,← Measure.map_map (H _) h.measurable,h.map_eq]
      exact (X.stationaryIncrements s t hst).map_eq
    laplace := by
      intro t θ hθ
      let g (ω : Ω) := Real.exp (θ*X.X t ω)
      have hg : Measurable g := ((H t).const_mul θ).exp
      have e := X.laplace t θ hθ
      refine ⟨?_,(?_ : (∫ ω,g (f ω) ∂Q)=_)⟩
      · apply (integrable_map_measure hg.aestronglyMeasurable h.measurable.aemeasurable).mp
        rw [h.map_eq]
        exact e.1
      ·
        have H' := integral_map (μ := Q) h.measurable.aemeasurable hg.aestronglyMeasurable
        rw [h.map_eq] at H'
        exact H'.symm.trans e.2 }
  exact ⟨𝒢,Y,fun _=>rfl,rfl,rfl,rfl,rfl⟩
