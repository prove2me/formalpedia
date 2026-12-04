-- Prove2me | Theorems.hex_3a.hex_69.Thm_P2M_GlobalTheory_PMon_Gauss__c_tc_8cfe5e8aae9b
-- name    : P2M_GlobalTheory_PMon_Gauss__c_tc_8cfe5e8aae9b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:02.824489+00:00
-- url     : https://prove2.me/theorems/3a69e01c-456c-55bc-be73-ffda15cc4054
-- title:
--   P2 M Global Theory PMon Gauss  c tc 8cfe5e8aae9b: P2 M Global Theory PMon Gauss  c tc 8cfe5e8aae9b
-- statement:
--   The P2 M Global Theory PMon Gauss  c tc 8cfe5e8aae9b construction uses the P2 M Global Theory PMon Gauss  c tc 8cfe5e8aae9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsTerFurther.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsTerFurther.lean#L13-L17

import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerFurther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss

theorem P2M_GlobalTheory_PMon_Gauss__c_tc_8cfe5e8aae9b (l : ℕ) [Fact l.Prime] (y : Formalism.Per.Fl l) : φc l (tc l y) = tc l (y ^ l) := by sorry

alias «GlobalTheory».«PMon».«Gauss».«φc_tc» := P2M_GlobalTheory_PMon_Gauss__c_tc_8cfe5e8aae9b
