-- Prove2me | solution 1 for KLP2012.Bridges.completeRefractionDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:31:37.869188+00:00
-- url     : https://prove2.me/submissions/4b53b0ca-2c46-418a-bb7e-06cfdc85d91a

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_d2.hex_63.Thm_KLP2012_Bridges_driverWithMappedFiltration
import Theorems.hex_1e.hex_d5.Thm_RefractedLevy2010_Bridges_completeRightFiltration
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

universe u

theorem solution {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω') (f : Ω' → Ω)
      (G : Filtration ℝ≥0 m') (Y : SpectrallyNegativeLevy Q G),
      MeasurePreserving f Q P ∧ G.IsRightContinuous ∧
      (∀ A : Set Ω',Q A=0 → MeasurableSet[G 0] A) ∧
      (∀ t,MeasurableSpace.comap f (𝓕 t) ≤ G t) ∧
      (∀ t ω,Y.X t ω=X.X t (f ω)) ∧
      Y.ψ=X.ψ ∧ Y.σ=X.σ ∧ Y.ν=X.ν ∧ Y.drift=X.drift := by
  let Ω' := NullMeasurableSpace Ω P
  letI m' : MeasurableSpace Ω' := NullMeasurableSpace.instMeasurableSpace
  let Q : Measure Ω' := P.completion
  let f (ω : Ω') : Ω := ω
  have hf : MeasurePreserving f Q P := by
    have hm : Measurable f := fun _ h=>h.nullMeasurableSet
    refine ⟨hm,?_⟩
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hm hB]
    rfl
  haveI : Q.IsComplete := Measure.completion.isComplete P
  obtain ⟨G0,Y0,hG0,hY0,hc0,hσ0,hν0⟩ := KLP2012.Bridges.driverWithMappedFiltration X f hf
  obtain ⟨G,hG,Y,hGle,hN,hPath,hσ,hν,hΨ,hd⟩ :=
    RefractedLevy2010.Bridges.completeRightFiltration Y0 (fun _ h=>measurableSet_of_null h)
  refine ⟨Ω',m',Q,f,G,Y,hf,hG,hN,fun t=>(hG0 t).symm ▸ hGle t,
    fun t ω=>by rw [hPath,hY0],?_,hσ.trans hσ0,hν.trans hν0,?_⟩
  · rw [hΨ,SpectrallyNegativeLevy.ψ,SpectrallyNegativeLevy.ψ,hc0,hσ0,hν0]
  · rw [hd,SpectrallyNegativeLevy.drift,SpectrallyNegativeLevy.drift,hc0,hν0]
