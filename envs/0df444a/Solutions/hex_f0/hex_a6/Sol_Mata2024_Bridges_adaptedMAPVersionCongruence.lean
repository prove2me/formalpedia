-- Prove2me | solution 1 for Mata2024.Bridges.adaptedMAPVersionCongruence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:42:19.393549+00:00
-- url     : https://prove2.me/submissions/5c6cf627-8500-409b-bc53-7b2d2dfe7e61

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω E V : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace V] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A B : ℝ≥0→Ω→V) (hA : Adapted (S.Fmap i) A)
    (h : ∀ t, A t =ᵐ[S.Pmap i] B t) :
    Adapted (S.Fmap i) B := by
  have key := (hS.2.2.2.2.2.2.2.2.2.2.2.2 i).2.2.2
  intro t
  intro s hs
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (show (S.Pmap i) {ω | A t ω ≠ B t ω} = 0 from h t)
  have hgen : ∀ C : Set Ω, C ⊆ N → MeasurableSet[S.Fmap i t] C := by
    intro C hC
    rw [key t]
    exact (le_sup_right : MeasurableSpace.generateFrom _ ≤ _ ⊔ MeasurableSpace.generateFrom _) _ (MeasurableSpace.measurableSet_generateFrom ⟨N, hNm, hN0, hC⟩)
  have hNF : MeasurableSet[S.Fmap i t] N := hgen N subset_rfl
  have heq : B t ⁻¹' s = (A t ⁻¹' s \ N) ∪ (B t ⁻¹' s ∩ N) := by
    ext ω
    simp only [mem_preimage, mem_union, Set.mem_sdiff, mem_inter_iff]
    by_cases hω : ω ∈ N
    · simp [hω]
    · have : A t ω = B t ω := by
        by_contra hne; exact hω (hNsub hne)
      simp [hω, this]
  rw [heq]
  exact ((hA t hs).diff hNF).union (hgen _ Set.inter_subset_right)
