-- Prove2me | Theorems.hex_12.hex_b9.Thm_GlobalTheory_CxCoh_JoinedTwoProof_joinedTwo_inst
-- name    : GlobalTheory.CxCoh.JoinedTwoProof.joinedTwo_inst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:00.719216+00:00
-- url     : https://prove2.me/theorems/12b9977b-efbc-5e25-a5ab-c4b2692f774e
-- title:
--   Joined Two Proof: joined Two inst
-- statement:
--   The Joined Two Proof construction uses the joined Two inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JoinedMapsAgreeCohomologyTwoInstances.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JoinedMapsAgreeCohomologyTwoInstances.lean#L46-L46

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_4a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyTwoInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.JoinedTwoProof
universe a b

theorem GlobalTheory.CxCoh.JoinedTwoProof.joinedTwo_inst : JoinedTwo.{1,1} ∧ JoinedTwo.{1,0} ∧ JoinedTwo.{0,0} := by sorry
