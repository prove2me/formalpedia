-- Prove2me | Theorems.hex_26.hex_3e.Thm_GlobalTheory_LKTrip_HTGroup_span_real_embedding_places
-- name    : GlobalTheory.LKTrip.HTGroup.span_real_embedding_places
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:14.288135+00:00
-- url     : https://prove2.me/theorems/263e79d8-471d-56b5-a81b-1a0211b92f59
-- title:
--   HTGroup: span real embedding places
-- statement:
--   The HTGroup construction uses the span real embedding places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRealTensorToProdMatrixAlgebrasInfPlaces.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRealTensorToProdMatrixAlgebrasInfPlaces.lean#L13-L21

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbOverSumInjective
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEmbeddingEqTop
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKTrip GlobalTheory.LKTrip.HTGroup

theorem GlobalTheory.LKTrip.HTGroup.span_real_embedding_places (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] :
    Submodule.span ℝ (Set.range fun (a : F) (v : InfinitePlace F) => v.embedding a) = ⊤ := by sorry
