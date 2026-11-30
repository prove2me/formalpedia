-- Prove2me | Theorems.hex_16.hex_a6.Thm_P2M_LateralTheory_E_PartCPf_PartC_of__c4a884bfd8d7
-- name    : P2M_LateralTheory_E_PartCPf_PartC_of__c4a884bfd8d7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:10.911134+00:00
-- url     : https://prove2.me/theorems/16a6ec93-77a1-5ba3-a7fa-135d9770306b
-- title:
--   P2 M Lateral Theory E Part CPf Part C of  c4a884bfd8d7: P2 M Lateral Theory E Part CPf Part C of  c4a884bfd8d7
-- statement:
--   The P2 M Lateral Theory E Part CPf Part C of  c4a884bfd8d7 construction uses the P2 M Lateral Theory E Part CPf Part C of  c4a884bfd8d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L65-L67

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial LateralTheory.E.PartDiagCut GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PartCPf

theorem P2M_LateralTheory_E_PartCPf_PartC_of__c4a884bfd8d7 (hs : Split) (hIP : LateralTheory.E.HensCut.IdemPart) (hA : LateralTheory.E.PartDiagCut.PartA) (hl : Lift) :
    LateralTheory.E.PartDiagCut.PartC := by sorry

alias «LateralTheory».«E».«PartCPf».«PartC_of'» := P2M_LateralTheory_E_PartCPf_PartC_of__c4a884bfd8d7
