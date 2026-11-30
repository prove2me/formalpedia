-- Prove2me | Theorems.hex_21.hex_41.Thm_GlobalTheory_QuadricHaar_exists_const
-- name    : GlobalTheory.QuadricHaar.exists_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:46:09.247631+00:00
-- url     : https://prove2.me/theorems/2141937d-b8c2-57a8-afea-fa7a256d5ff1
-- title:
--   Quadric Haar: exists const
-- statement:
--   The Quadric Haar construction uses the exists const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/InvariantMeasureQuadricMulHaarStabilizer.lean#L16-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/InvariantMeasureQuadricMulHaarStabilizer.lean#L16-L114

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal Pointwise
open GlobalTheory GlobalTheory.QuadricHaar

theorem GlobalTheory.QuadricHaar.exists_const {G H X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (a : G → X → X) (a_mul : ∀ g h x, a (g * h) x = a g (a h x)) (a_one : ∀ x, a 1 x = x)
    (a_meas : ∀ g, Measurable (a g)) (x₀ : X) (a_cont : Continuous fun g => a g x₀)
    (S : X → Prop) (j : H →* G) (ν : Measure X) (μ : Measure G) (μ' : Measure H)
    (hj : IsClosedEmbedding j) (hr : Set.range j = {g | a g x₀ = x₀})
    [IsFiniteMeasureOnCompacts ν] (hS : ∀ᵐ y ∂ν, S y) (hν : ∀ g, ν.map (a g) = ν)
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    ∃ κ : ℝ≥0, ∀ s : X → G, (Measurable s ∧ ∀ y, S y → a (s y) x₀ = y) →
      ∀ f : G → ℝ≥0∞, Measurable f →
        ∫⁻ y, (∫⁻ g', f (s y * j g') ∂μ') ∂ν = κ * ∫⁻ g, f g ∂μ := by sorry
