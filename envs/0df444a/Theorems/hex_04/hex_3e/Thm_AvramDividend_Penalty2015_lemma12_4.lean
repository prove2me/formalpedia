-- Prove2me | Theorems.hex_04.hex_3e.Thm_AvramDividend_Penalty2015_lemma12_4
-- name    : AvramDividend.Penalty2015.lemma12_4
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:26:23.474163+00:00
-- url     : https://prove2.me/theorems/043ed3a1-9e40-5db7-bdea-73dea0a4b6b4
-- title:
--   Lemma 12.4 (Associated-policy submartingale)
-- statement:
--   For a stochastic HJB solution satisfying the endpoint regularity condition (12.1), its associated dividend policy exists and its stopped controlled value process is a uniformly integrable submartingale.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
--
--   This is the corrected stochastic formulation with the independent zero-reflection boundary condition.
--
--   The associated policy must also give an expected initial controlled value at least the original candidate value, including the initial intervention. This supplies the independent policy premise of the corrected comparison principle.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 12.4.

import Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem lemma12_4 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (g : ℝ → ℝ) (hg : IsStochasticSolution L q K w g)
    (hreg : HJBRegularity K g)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ D : ℝ≥0 → Ω → ℝ, IsAssociatedPolicy L q K x g D ∧
      g x ≤ (∫ ω, controlledValueProcess L .through q K x w g D 0 ω ∂P) ∧
      Submartingale (controlledValueProcess L .through q K x w g D) 𝓕 P ∧
      UniformIntegrable (controlledValueProcess L .through q K x w g D) 1 P := by
  sorry

end AvramDividend.Penalty2015
