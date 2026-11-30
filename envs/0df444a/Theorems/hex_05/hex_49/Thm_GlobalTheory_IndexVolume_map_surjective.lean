-- Prove2me | Theorems.hex_05.hex_49.Thm_GlobalTheory_IndexVolume_map_surjective
-- name    : GlobalTheory.IndexVolume.map_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:08:36.582195+00:00
-- url     : https://prove2.me/theorems/0549859d-6f9a-5f57-abc3-e00a70383187
-- title:
--   Index Volume: map surjective
-- statement:
--   The Index Volume construction uses the map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L55-L62

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.IndexVolume.map_surjective (n : Type) [Fintype n] [DecidableEq n] :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n) (IsLocalRing.residue O)) := by sorry
