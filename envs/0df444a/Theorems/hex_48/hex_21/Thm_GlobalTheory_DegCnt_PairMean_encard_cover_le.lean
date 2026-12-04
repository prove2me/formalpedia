-- Prove2me | Theorems.hex_48.hex_21.Thm_GlobalTheory_DegCnt_PairMean_encard_cover_le
-- name    : GlobalTheory.DegCnt.PairMean.encard_cover_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:48:31.745533+00:00
-- url     : https://prove2.me/theorems/4821a522-772c-5e64-bc82-886f30b0f709
-- title:
--   Pair Mean: encard cover le
-- statement:
--   The Pair Mean construction uses the encard cover le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscNResNeZero.lean#L215-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscNResNeZero.lean#L215-L226

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_e7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLatticeStatement
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairsIsometryNoFixedVectorCountBoundStatement
import Definitions.hex_8a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpaceStatement
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_d0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscNResNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PairMean

theorem GlobalTheory.DegCnt.PairMean.encard_cover_le {α ι : Type} (S A₁ A₂ : Set α) (I : Finset ι) (F : ι → Set α)
    (h : S ⊆ A₁ ∪ A₂ ∪ ⋃ i ∈ I, F i) :
    ((S.encard : ℕ∞) : ℝ≥0∞) ≤ (A₁.encard : ℕ∞) + (A₂.encard : ℕ∞) + ∑ i ∈ I, (((F i).encard : ℕ∞) : ℝ≥0∞) := by sorry
