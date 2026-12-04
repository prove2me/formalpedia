-- Prove2me | Theorems.hex_17.hex_fd.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad_denLE_biUnion
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.denLE_biUnion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:05:05.625387+00:00
-- url     : https://prove2.me/theorems/17fdaada-00bd-5f96-8c51-fc6d353471d3
-- title:
--   Bad: den LE bi Union
-- statement:
--   The Bad construction uses the den LE bi Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L26-L34

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
variable {V H : Type} [MeasurableSpace V] [MeasurableSpace H]
  {μ : Measure V} {ν : Measure H} {q : V → H}

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.denLE_biUnion {ι : Type} (I : Finset ι) (S : ι → Set V) (C : ι → ℝ≥0∞)
    (h : ∀ i ∈ I, DenLE μ ν q (S i) (C i)) :
    DenLE μ ν q (⋃ i ∈ I, S i) (∑ i ∈ I, C i) := by sorry
