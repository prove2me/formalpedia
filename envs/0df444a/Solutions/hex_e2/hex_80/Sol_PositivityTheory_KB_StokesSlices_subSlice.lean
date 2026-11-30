-- Prove2me | solution 1 for PositivityTheory.KB.StokesSlices.subSlice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:49:14.782492+00:00
-- url     : https://prove2.me/submissions/4843cd32-ee7d-415d-931d-a8423b93bab1

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Theorems.hex_02.hex_32.Thm_P2M_PositivityTheory_KB_StokesSlices_mem___insertNth_39d2ff36c3b3
import Theorems.hex_b6.hex_99.Thm_P2M_PositivityTheory_KB_StokesSlices_isCompact___d3d5cc6cd51b
import Theorems.hex_96.hex_e0.Thm_P2M_PositivityTheory_KB_StokesSlices_measurableSet___24c146745ec4
import Theorems.hex_81.hex_1e.Thm_P2M_PositivityTheory_KB_StokesSlices_integrableOn___insertNth_29bc52ab60d3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution : SubSlice := by
  intro m i G D W hW hΔW hG hD hderiv
  set e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm with he_def
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm _
  have he : ∀ p : ℝ × (Fin m → ℝ), e p = i.insertNth p.1 p.2 := fun p => rfl
  have hDint : IntegrableOn D (Δ (m + 1)) :=
    (hD.mono hΔW).integrableOn_compact (isCompact_Δ _)
  have hS : MeasurableSet (e ⁻¹' Δ (m + 1)) := e.measurable (measurableSet_Δ _)
  have hFint : IntegrableOn (fun p => D (e p)) (e ⁻¹' Δ (m + 1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hem.integrableOn_comp_preimage e.measurableEmbedding).2 hDint
  rw [← hem.map_eq, setIntegral_map_equiv, Measure.volume_eq_prod,
    ← integral_indicator hS, integral_prod_symm _ ((integrable_indicator_iff hS).2 hFint)]
  have hA := integrableOn_Δ_insertNth i G W hΔW hG (fun s => 1 - ∑ j, s j)
    (continuous_const.sub (continuous_finset_sum _ fun j _ => continuous_apply j))
    (fun s hs => by have := hs.2; linarith) (fun s hs => le_rfl)
  have hB := integrableOn_Δ_insertNth i G W hΔW hG (fun _ => 0) continuous_const
    (fun s hs => le_rfl) (fun s hs => by have := hs.2; linarith)
  rw [← integral_sub hA hB, ← integral_indicator (measurableSet_Δ m)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Δ m
  · rw [Set.indicator_of_mem hs]
    have ha : 0 ≤ 1 - ∑ j, s j := by have := hs.2; linarith
    have h1 : ∀ x, (e ⁻¹' Δ (m + 1)).indicator (fun p => D (e p)) (x, s) =
        (Icc 0 (1 - ∑ j, s j)).indicator (fun x => D (i.insertNth x s)) x := by
      intro x
      by_cases hx : x ∈ Icc 0 (1 - ∑ j, s j)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem]
        · rw [he]
        · show e (x, s) ∈ Δ (m + 1)
          rw [he]
          exact (mem_Δ_insertNth i x s).2 ⟨hs, hx⟩
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
        show e (x, s) ∉ Δ (m + 1)
        rw [he]
        exact fun h => hx ((mem_Δ_insertNth i x s).1 h).2
    simp_rw [h1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha]
    have hcs : Continuous fun x : ℝ => Fin.insertNth (α := fun _ => ℝ) i x s := by
      fun_prop
    have hin : ∀ x ∈ Icc 0 (1 - ∑ j, s j), i.insertNth x s ∈ W :=
      fun x hx => hΔW ((mem_Δ_insertNth i x s).2 ⟨hs, hx⟩)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => G (i.insertNth x s))
    · intro x hx
      rw [Set.uIcc_of_le ha] at hx
      have := hderiv _ (hin x hx)
      simpa [Fin.update_insertNth, Fin.insertNth_apply_same] using this
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ha]
      exact hD.comp hcs.continuousOn hin
  · rw [Set.indicator_of_notMem hs]
    have h1 : ∀ x, (e ⁻¹' Δ (m + 1)).indicator (fun p => D (e p)) (x, s) = 0 := by
      intro x
      apply Set.indicator_of_notMem
      show e (x, s) ∉ Δ (m + 1)
      rw [he]
      exact fun h => hs ((mem_Δ_insertNth i x s).1 h).1
    simp_rw [h1]
    simp
end PositivityTheory.KB.StokesSlices
