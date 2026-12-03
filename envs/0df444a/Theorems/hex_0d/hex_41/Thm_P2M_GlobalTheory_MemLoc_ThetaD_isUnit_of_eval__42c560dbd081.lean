-- Prove2me | Theorems.hex_0d.hex_41.Thm_P2M_GlobalTheory_MemLoc_ThetaD_isUnit_of_eval__42c560dbd081
-- name    : P2M_GlobalTheory_MemLoc_ThetaD_isUnit_of_eval__42c560dbd081
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:32:06.298216+00:00
-- url     : https://prove2.me/theorems/0d410d85-b798-58d5-b9a6-f165f0ebd373
-- title:
--   P2 M Global Theory Mem Loc Theta D is Unit of eval  42c560dbd081: P2 M Global Theory Mem Loc Theta D is Unit of eval  42c560dbd081
-- statement:
--   The P2 M Global Theory Mem Loc Theta D is Unit of eval  42c560dbd081 construction uses the P2 M Global Theory Mem Loc Theta D is Unit of eval  42c560dbd081 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L42-L55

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
variable {R : Type} [CommRing R] (I : Ideal R)

theorem P2M_GlobalTheory_MemLoc_ThetaD_isUnit_of_eval__42c560dbd081 (y : AdicCompletion I R) (hy : IsUnit (AdicCompletion.evalₐ I 1 y)) :
    IsUnit y := by sorry

alias «GlobalTheory».«MemLoc».«ThetaD».«isUnit_of_evalₐ» := P2M_GlobalTheory_MemLoc_ThetaD_isUnit_of_eval__42c560dbd081
