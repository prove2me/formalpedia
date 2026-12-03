-- Prove2me | Theorems.hex_0b.hex_7f.Thm_P2M_GlobalTheory_MemLoc_ThetaD___surj_ef291a2ca6f7
-- name    : P2M_GlobalTheory_MemLoc_ThetaD___surj_ef291a2ca6f7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:05.270256+00:00
-- url     : https://prove2.me/theorems/0b7f13d4-42d3-5927-b9ea-3512646b7f2d
-- title:
--   P2 M Global Theory Mem Loc Theta D   surj ef291a2ca6f7: P2 M Global Theory Mem Loc Theta D   surj ef291a2ca6f7
-- statement:
--   The P2 M Global Theory Mem Loc Theta D   surj ef291a2ca6f7 construction uses the P2 M Global Theory Mem Loc Theta D   surj ef291a2ca6f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L75-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L75-L75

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

theorem P2M_GlobalTheory_MemLoc_ThetaD___surj_ef291a2ca6f7 : Function.Surjective (Per.θ l) := by sorry

alias «GlobalTheory».«MemLoc».«ThetaD».«θ_surj» := P2M_GlobalTheory_MemLoc_ThetaD___surj_ef291a2ca6f7
