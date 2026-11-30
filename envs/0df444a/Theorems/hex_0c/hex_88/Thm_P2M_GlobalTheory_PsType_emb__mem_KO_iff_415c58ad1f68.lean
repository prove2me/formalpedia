-- Prove2me | Theorems.hex_0c.hex_88.Thm_P2M_GlobalTheory_PsType_emb__mem_KO_iff_415c58ad1f68
-- name    : P2M_GlobalTheory_PsType_emb__mem_KO_iff_415c58ad1f68
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:30:44.357867+00:00
-- url     : https://prove2.me/theorems/0c886a54-2f4a-48f2-9f1f-259aadd939f2
-- title:
--   P2 M Global Theory Ps Type emb  mem KO iff 415c58ad1f68: P2 M Global Theory Ps Type emb  mem KO iff 415c58ad1f68
-- statement:
--   The P2 M Global Theory Ps Type emb  mem KO iff 415c58ad1f68 construction uses the P2 M Global Theory Ps Type emb  mem KO iff 415c58ad1f68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L38-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L38-L70

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_e6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockDiagonalPrincipalSeriesCongruenceSubgroupSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}

theorem P2M_GlobalTheory_PsType_emb__mem_KO_iff_415c58ad1f68 (a : GL (Fin r) k) (b : GL (Fin t) k) :
    emb₂ k (stdSum (rfl : r + t = r + t)) (a, b) ∈ KO k (Fin (r + t)) ↔
      a ∈ KO k (Fin r) ∧ b ∈ KO k (Fin t) := by sorry

alias «GlobalTheory».«PsType».«emb₂_mem_KO_iff» := P2M_GlobalTheory_PsType_emb__mem_KO_iff_415c58ad1f68
