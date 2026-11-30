-- Prove2me | Theorems.hex_2b.hex_c1.Thm_GlobalTheory_AlmostEt_smul_mem_fix
-- name    : GlobalTheory.AlmostEt.smul_mem_fix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:39:48.228295+00:00
-- url     : https://prove2.me/theorems/2bc118e2-e8f3-5cf3-88dc-17dc1bb5ff64
-- title:
--   Almost Et: smul mem fix
-- statement:
--   The Almost Et construction uses the smul mem fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleOfMovesIntegers.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleOfMovesIntegers.lean#L18-L28

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_9a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeparatingFamilySumClosedUnderProdStatement
import Definitions.hex_12.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleOfMovesIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
open Topology

theorem GlobalTheory.AlmostEt.smul_mem_fix {L : Type} [Field L] {G : Type} [Group G] [MulSemiringAction G L]
    (N : Subgroup G) [hN : N.Normal] (g : G) {y : L} (hy : y ∈ Fix L N) : g • y ∈ Fix L N := by sorry
