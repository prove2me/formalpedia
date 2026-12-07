-- Prove2me | Theorems.hex_25.hex_28.Thm_GlobalTheory_Published_cuspTraceClass_of_factorisation
-- name    : GlobalTheory.Published.cuspTraceClass_of_factorisation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:44.810381+00:00
-- url     : https://prove2.me/theorems/25288235-5d0d-5b10-b810-e2e352998fee
-- title:
--   Published: cusp Trace Class of factorisation
-- statement:
--   The Published construction uses the cusp Trace Class of factorisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspTraceClassOfFactorisation.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspTraceClassOfFactorisation.lean#L9-L10

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_1a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspDiscreteDecompositionOfDecay
import Definitions.hex_7e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspidalModerateGrowthRapidDecayStatement
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspTraceClassOfFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.cuspTraceClass_of_factorisation : DixmierMalliavinFactorisation → CuspTraceClass := by sorry
