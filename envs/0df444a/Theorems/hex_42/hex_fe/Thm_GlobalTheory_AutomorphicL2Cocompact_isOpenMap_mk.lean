-- Prove2me | Theorems.hex_42.hex_fe.Thm_GlobalTheory_AutomorphicL2Cocompact_isOpenMap_mk
-- name    : GlobalTheory.AutomorphicL2Cocompact.isOpenMap_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:53:31.384499+00:00
-- url     : https://prove2.me/theorems/42fe1cbe-f67e-4d09-a4d8-ceff24ba0be5
-- title:
--   Automorphic L2 Cocompact: is Open Map mk
-- statement:
--   The Automorphic L2 Cocompact construction uses the is Open Map mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompactImageEqUniv.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompactImageEqUniv.lean#L8-L23

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_3a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactImageEqUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.AutomorphicL2Cocompact

theorem GlobalTheory.AutomorphicL2Cocompact.isOpenMap_mk {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) :
    IsOpenMap (mk Γ) := by sorry
