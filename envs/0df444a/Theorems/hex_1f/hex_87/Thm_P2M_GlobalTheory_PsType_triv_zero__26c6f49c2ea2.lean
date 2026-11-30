-- Prove2me | Theorems.hex_1f.hex_87.Thm_P2M_GlobalTheory_PsType_triv_zero__26c6f49c2ea2
-- name    : P2M_GlobalTheory_PsType_triv_zero__26c6f49c2ea2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:30:37.195901+00:00
-- url     : https://prove2.me/theorems/1f874621-78a9-4950-a4ce-7f4fb30449e6
-- title:
--   P2 M Global Theory Ps Type triv zero  26c6f49c2ea2: P2 M Global Theory Ps Type triv zero  26c6f49c2ea2
-- statement:
--   The P2 M Global Theory Ps Type triv zero  26c6f49c2ea2 construction uses the P2 M Global Theory Ps Type triv zero  26c6f49c2ea2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L11-L17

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

theorem P2M_GlobalTheory_PsType_triv_zero__26c6f49c2ea2 (χ : kˣ →* ℂˣ) : Triv χ (0 : k) := by sorry

alias «GlobalTheory».«PsType».«triv_zero'» := P2M_GlobalTheory_PsType_triv_zero__26c6f49c2ea2
