-- Prove2me | solution 1 for OTSensitivity.Consist.theorem_21_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:23:08.148881+00:00
-- url     : https://prove2.me/submissions/eee68b23-bebe-4d12-a889-c81fa8c62ca4

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation
import Theorems.hex_7e.hex_e2.Thm_OTSensitivity_Consist_eq_82

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal


open OTSensitivity.Consist in
theorem solution {𝒳 𝒴 : Type*}
    [Fintype 𝒳] [TopologicalSpace 𝒳] [DiscreteTopology 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : IsCost k)
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha : IsSeparateCostBound k a₁ a₂)
    (πs : ℕ → ProbabilityMeasure (𝒳 × 𝒴)) (π : ProbabilityMeasure (𝒳 × 𝒴))
    (hπ : Tendsto πs atTop (𝓝 π))
    (h73 : MomentConvergence a₁ a₂ (fun N => (πs N : Measure (𝒳 × 𝒴))) (π : Measure (𝒳 × 𝒴)))
    (κs : ℕ → Kernel 𝒳 𝒴)
    (hκs : ∀ N, IsCondDistrib (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd ‹MeasurableSpace 𝒳›
      (κs N))
    (κ : Kernel 𝒳 𝒴)
    (hκ : IsCondDistrib (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd ‹MeasurableSpace 𝒳› κ) :
    Tendsto (fun N => xi k (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (κs N)) atTop
      (𝓝 (xi k (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd κ)) := by
  classical
  let e := Fintype.equivFin 𝒳
  let C : Fin (Fintype.card 𝒳) → Set 𝒳 := fun h => {e.symm h}
  have hmeas : ∀ s : Set 𝒳, MeasurableSet s := fun s => MeasurableSet.of_discrete
  have hC : IsFinitePartition C := by
    refine ⟨fun h => hmeas _, fun h h' hh => ?_, ?_⟩
    · simp only [C, Set.disjoint_singleton]
      exact fun h2 => hh (e.symm.injective h2)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, C, Set.mem_singleton_iff]
      exact ⟨e x, by simp⟩
  have hσ : ‹MeasurableSpace 𝒳› = cellSigma C := by
    refine le_antisymm (fun s _ => ?_) (MeasurableSpace.generateFrom_le fun s _ => hmeas s)
    have hsing : ∀ x, MeasurableSet[cellSigma C] {x} := fun x =>
      MeasurableSpace.measurableSet_generateFrom ⟨e x, by simp [C]⟩
    have : s = ⋃ x : s, {(x : 𝒳)} := by ext y; simp
    rw [this]
    exact MeasurableSet.iUnion fun x => hsing x
  have hCπ : ∀ h, (π : Measure (𝒳 × 𝒴)).fst (frontier (C h)) = 0 := by
    intro h
    rw [(isClopen_discrete (C h)).frontier_eq, measure_empty]
  have hκs' : ∀ N, IsCondDistrib (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (cellSigma C)
      (κs N) := by
    intro N
    obtain ⟨h1, h2, h3⟩ := hκs N
    refine ⟨h1, fun B hB => ?_, fun A hA B hB => h3 A (hmeas A) B hB⟩
    have := h2 B hB
    exact this.mono (le_of_eq hσ) le_rfl
  have hκ' : IsCondDistrib (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (cellSigma C) κ := by
    obtain ⟨h1, h2, h3⟩ := hκ
    refine ⟨h1, fun B hB => ?_, fun A hA B hB => h3 A (hmeas A) B hB⟩
    have := h2 B hB
    exact this.mono (le_of_eq hσ) le_rfl
  exact OTSensitivity.Consist.eq_82 k hk a₁ a₂ ha πs π hπ h73 C hC hCπ κs hκs' κ hκ'
