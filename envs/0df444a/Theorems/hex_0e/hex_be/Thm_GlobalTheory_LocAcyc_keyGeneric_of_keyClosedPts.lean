-- Prove2me | Theorems.hex_0e.hex_be.Thm_GlobalTheory_LocAcyc_keyGeneric_of_keyClosedPts
-- name    : GlobalTheory.LocAcyc.keyGeneric_of_keyClosedPts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:09:57.377581+00:00
-- url     : https://prove2.me/theorems/0ebe572f-982d-543d-8ba9-bc764d7adf3c
-- title:
--   Loc Acyc: key Generic of key Closed Pts
-- statement:
--   The Loc Acyc construction uses the key Generic of key Closed Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyGenericOfKeyClosedPts.lean#L67-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyGenericOfKeyClosedPts.lean#L67-L112

import Mathlib
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_3a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadTorsorToEtaleAlgebraStatement
import Definitions.hex_60.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOverClosedPointClosedFibreStatement
import Definitions.hex_30.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionStrictHenselisationClosedFibrePointStatement
import Definitions.hex_ab.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecialisationToStrictlyHenselianStatement
import Definitions.hex_cf.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyGenericOfKeyClosedPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LocAcyc

theorem GlobalTheory.LocAcyc.keyGeneric_of_keyClosedPts : KeyClosedPts → KeyGeneric := by sorry
