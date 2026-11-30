-- Prove2me | Theorems.hex_2b.hex_8e.Thm_P2M_GlobalTheory_PsType_emb__std_apply_b51c272e2f00
-- name    : P2M_GlobalTheory_PsType_emb__std_apply_b51c272e2f00
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:55.701805+00:00
-- url     : https://prove2.me/theorems/2b8e034d-6344-4dd0-991f-04835d393662
-- title:
--   P2 M Global Theory Ps Type emb  std apply b51c272e2f00: P2 M Global Theory Ps Type emb  std apply b51c272e2f00
-- statement:
--   The P2 M Global Theory Ps Type emb  std apply b51c272e2f00 construction uses the P2 M Global Theory Ps Type emb  std apply b51c272e2f00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L29-L32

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

theorem P2M_GlobalTheory_PsType_emb__std_apply_b51c272e2f00 (a : GL (Fin r) k) (b : GL (Fin t) k) (x y : Fin r ⊕ Fin t) :
    (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)).val (stdSum rfl x) (stdSum rfl y) =
      fromBlocks a.val 0 0 b.val x y := by sorry

alias «GlobalTheory».«PsType».«emb₂_std_apply» := P2M_GlobalTheory_PsType_emb__std_apply_b51c272e2f00
