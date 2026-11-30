-- Prove2me | Theorems.hex_09.hex_1a.Thm_ThreeSum_WeightedPhysicalEuler_physical_near
-- name    : ThreeSum.WeightedPhysicalEuler.physical_near
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:57:55.902817+00:00
-- url     : https://prove2.me/theorems/091afd02-b473-46a0-b998-aa0a2799b322
-- title:
--   Weighted Physical Euler: physical near
-- statement:
--   The Weighted Physical Euler construction uses the physical near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/PhysicalEuler.lean#L44-L46
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/PhysicalEuler.lean#L44-L46

import Definitions.hex_a8.hex_80.Def_Submission_Weighted_EulerMetadata
import Definitions.hex_a3.hex_8b.Def_Submission_ThreeSum_LightTernaryEulerMemo
import Definitions.hex_9e.hex_cd.Def_Submission_ThreeSum_TernaryPartialEuler
import Definitions.hex_4c.hex_b9.Def_Submission_Weighted_PhysicalEuler
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedPhysicalEuler
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.TernaryCodeSemantics
open ThreeSum.WeightedBankEnumeration (cacheCost)
set_option maxHeartbeats 3000000

theorem ThreeSum.WeightedPhysicalEuler.physical_near {N bv nv j : ℕ} (bankWords nearWords : ℕ → TritWord N) :
    physicalWord bankWords nearWords bv nv (nv+j)=nearWords j := by sorry
