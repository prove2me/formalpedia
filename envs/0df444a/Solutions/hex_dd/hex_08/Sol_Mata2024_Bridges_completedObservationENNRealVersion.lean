-- Prove2me | solution 1 for Mata2024.Bridges.completedObservationENNRealVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:38:24.004116+00:00
-- url     : https://prove2.me/submissions/009f6643-87b8-4370-a18d-253b88b357a3

import Theorems.hex_88.hex_fb.Thm_Mata2024_Bridges_completedObservationEventRepresentative
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω U : Type} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    (P : Measure Ω) (X : Ω → U) (f : Ω → ℝ≥0∞)
    (hf : Measurable[(mU.comap X) ⊔ MeasurableSpace.generateFrom
      {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] f) :
    ∃ g : U → ℝ≥0∞, Measurable g ∧ f =ᵐ[P] fun ω => g (X ω) := by
  let e (q : ℚ) := (Real.toNNReal (q : ℝ) : ℝ≥0∞)
  have hCut (q : ℚ) : ∃ T : Set U, MeasurableSet T ∧
      ∀ᵐ ω ∂P, (f ω ≤ e q ↔ X ω ∈ T) := by
    let A : Set Ω := f ⁻¹' Iic (e q)
    have hm : MeasurableSet[(mU.comap X) ⊔ MeasurableSpace.generateFrom
        {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] A :=
      hf measurableSet_Iic
    obtain ⟨B,hB,hEq⟩ :=
      Mata2024.Bridges.completedObservationEventRepresentative P (mU.comap X) A hm
    obtain ⟨T,hmT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    exact ⟨T,hmT,hEq⟩
  choose T hT hEq using hCut
  classical
  let g (u : U) := ⨅ q : ℚ, if u ∈ T q then e q else ⊤
  refine ⟨g,Measurable.iInf (fun q => Measurable.ite (hT q) measurable_const measurable_const),?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with ω ho
  change f ω = g (X ω)
  apply le_antisymm
  · apply le_iInf
    intro q
    by_cases h : X ω ∈ T q
    · simpa only [if_pos h] using (ho q).mpr h
    · simp [h]
  · by_contra! h
    obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    have H₁ : f ω ≤ e q := by simpa only [e] using h₁.le
    have H₂ : e q < g (X ω) := by simpa only [e] using h₂
    have hg : g (X ω) ≤ e q := by
      have h := iInf_le (fun q : ℚ => if X ω ∈ T q then e q else ⊤) q
      simpa only [if_pos ((ho q).mp H₁)] using h
    exact H₂.not_ge hg
