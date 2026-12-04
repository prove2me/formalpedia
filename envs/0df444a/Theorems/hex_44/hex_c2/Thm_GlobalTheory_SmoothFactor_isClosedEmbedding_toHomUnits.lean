-- Prove2me | Theorems.hex_44.hex_c2.Thm_GlobalTheory_SmoothFactor_isClosedEmbedding_toHomUnits
-- name    : GlobalTheory.SmoothFactor.isClosedEmbedding_toHomUnits
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:04:58.879654+00:00
-- url     : https://prove2.me/theorems/44c27378-4238-5195-9013-b64ed5667a31
-- title:
--   Smooth Factor: is Closed Embedding to Hom Units
-- statement:
--   The Smooth Factor construction uses the is Closed Embedding to Hom Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsClosedEmbeddingOfLocallyCompact.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsClosedEmbeddingOfLocallyCompact.lean#L46-L51

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField GlobalTheory.Orb Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv)
open scoped Topology ContDiff Matrix
noncomputable section
open GlobalTheory
open GlobalTheory.SmoothFactor

theorem GlobalTheory.SmoothFactor.isClosedEmbedding_toHomUnits {H n : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [Fintype n] [DecidableEq n] {ι : H →* Matrix n n ℂ}
    (h : Topology.IsEmbedding (matCoord ι)) : Topology.IsClosedEmbedding (ι.toHomUnits : H → GL n ℂ) := by sorry
