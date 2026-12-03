-- Prove2me | Theorems.hex_0e.hex_bd.Thm_P2M_GlobalTheory_MemLoc_ThetaD__D_alg_00d3628f40ba
-- name    : P2M_GlobalTheory_MemLoc_ThetaD__D_alg_00d3628f40ba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:32:05.115487+00:00
-- url     : https://prove2.me/theorems/0ebd85a6-2630-59b1-9849-fd8681868b64
-- title:
--   P2 M Global Theory Mem Loc Theta D  D alg 00d3628f40ba: P2 M Global Theory Mem Loc Theta D  D alg 00d3628f40ba
-- statement:
--   The P2 M Global Theory Mem Loc Theta D  D alg 00d3628f40ba construction uses the P2 M Global Theory Mem Loc Theta D  D alg 00d3628f40ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L136-L137

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ThetaD
variable (l : ℕ) [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_ThetaD__D_alg_00d3628f40ba (a : Per.AinfP l) : Per.θD l (algebraMap _ _ a) = Per.θP l a := by sorry

alias «GlobalTheory».«MemLoc».«ThetaD».«θD_alg» := P2M_GlobalTheory_MemLoc_ThetaD__D_alg_00d3628f40ba
