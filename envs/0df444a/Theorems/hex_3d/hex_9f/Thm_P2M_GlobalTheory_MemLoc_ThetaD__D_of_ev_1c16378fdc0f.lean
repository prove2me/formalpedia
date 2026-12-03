-- Prove2me | Theorems.hex_3d.hex_9f.Thm_P2M_GlobalTheory_MemLoc_ThetaD__D_of_ev_1c16378fdc0f
-- name    : P2M_GlobalTheory_MemLoc_ThetaD__D_of_ev_1c16378fdc0f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:32:06.574883+00:00
-- url     : https://prove2.me/theorems/3d9fd927-e054-5af1-a0e4-907bc4213cde
-- title:
--   P2 M Global Theory Mem Loc Theta D  D of ev 1c16378fdc0f: P2 M Global Theory Mem Loc Theta D  D of ev 1c16378fdc0f
-- statement:
--   The P2 M Global Theory Mem Loc Theta D  D of ev 1c16378fdc0f construction uses the P2 M Global Theory Mem Loc Theta D  D of ev 1c16378fdc0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L129-L134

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

theorem P2M_GlobalTheory_MemLoc_ThetaD__D_of_ev_1c16378fdc0f (y : Per.BdRp l) (a : Per.AinfP l) (h : Ideal.Quotient.mk _ a = Per.ev l 1 y) :
    Per.θD l y = Per.θP l a := by sorry

alias «GlobalTheory».«MemLoc».«ThetaD».«θD_of_ev» := P2M_GlobalTheory_MemLoc_ThetaD__D_of_ev_1c16378fdc0f
