-- Prove2me | solution 1 for AdaptiveRefresh.Main.tape_outer_measure_preimage
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T18:18:22.835575+00:00
-- url     : https://prove2.me/submissions/4c54e83a-53f0-4b1d-b7c6-35245509cf23

import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
import Mathlib.MeasureTheory.Measure.RegularityCompacts

open MeasureTheory Set

open AdaptiveRefresh.Main

/-- On the continuous tape space, a measurable measure-preserving map preserves
outer measure of every preimage. This allows the forward coupling to handle the
unrestricted output predicate in the RAM transfer theorem. -/
theorem solution {f : (ℕ → ℝ) → (ℕ → ℝ)}
    (hf : MeasurePreserving f continuousTapeLaw continuousTapeLaw) (A : Set (ℕ → ℝ)) :
    continuousTapeLaw (f ⁻¹' A) = continuousTapeLaw A := by
  let μ := continuousTapeLaw
  let : IsProbabilityMeasure μ := by dsimp [μ, continuousTapeLaw]; infer_instance
  let g (x : ℕ → ℝ) := (x, f x)
  have hg : Measurable g := measurable_id.prodMk hf.measurable
  let ν := μ.map g
  let M := toMeasurable μ (f ⁻¹' A)
  let N := toMeasurable μ A
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  let D := (f ⁻¹' N) \ M
  let E : Set ((ℕ → ℝ) × (ℕ → ℝ)) := Prod.fst ⁻¹' D ∩ {z | f z.1 = z.2}
  have hE : MeasurableSet E := (measurable_fst ((hf.measurable hN).diff hM)).inter
    (measurableSet_eq_fun (hf.measurable.comp measurable_fst) measurable_snd)
  have hD : μ D = ν E := by
    change _ = μ.map g E
    rw [Measure.map_apply hg hE]
    congr 1
    ext x
    simp [g, E]
  have hz : μ D = 0 := by
    rw [hD, hE.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν E), ENNReal.iSup_eq_zero]
    intro K
    simp only [ENNReal.iSup_eq_zero]
    intro hKE hK
    let C := Prod.snd '' K
    have hC : MeasurableSet C := (hK.image continuous_snd).isClosed.measurableSet
    have hCN : C ⊆ N := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨h1,h2⟩ := hKE hz
      exact h2 ▸ h1.1
    have hAC : A ∩ C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨ha,z,hz,rfl⟩
      obtain ⟨h1,h2⟩ := hKE hz
      exact h1.2 (subset_toMeasurable μ (f ⁻¹' A) (show f z.1 ∈ A by rw [h2]; exact ha))
    have hzero : μ C = 0 := by
      have h := μ.measure_toMeasurable_inter hC (measure_ne_top μ A)
      change μ (N ∩ C) = _ at h
      rwa [inter_eq_right.mpr hCN, hAC, measure_empty] at h
    apply le_zero_iff.mp
    change μ.map g K ≤ 0
    rw [Measure.map_apply hg hK.isClosed.measurableSet, ← hzero, ← hf.measure_preimage hC.nullMeasurableSet]
    exact measure_mono (fun x hx => ⟨g x,hx,rfl⟩)
  have hnull : μ (f ⁻¹' N) ≤ μ M := by
    calc
      _ ≤ μ (M ∪ D) := measure_mono (fun x hx => by
        by_cases h : x ∈ M
        · exact Or.inl h
        · exact Or.inr ⟨hx,h⟩)
      _ ≤ μ M + μ D := measure_union_le _ _
      _ = _ := by rw [hz, add_zero]
  have heq : μ (f ⁻¹' N) = μ N := hf.measure_preimage hN.nullMeasurableSet
  change μ (f ⁻¹' A) = μ A
  apply le_antisymm
  · calc
      _ ≤ μ (f ⁻¹' N) := measure_mono (preimage_mono (subset_toMeasurable μ A))
      _ = μ N := heq
      _ = _ := measure_toMeasurable _
  · simpa only [heq, M, N, measure_toMeasurable] using hnull


