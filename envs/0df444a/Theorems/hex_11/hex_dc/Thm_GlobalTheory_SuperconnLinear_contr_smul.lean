-- Prove2me | Theorems.hex_11.hex_dc.Thm_GlobalTheory_SuperconnLinear_contr_smul
-- name    : GlobalTheory.SuperconnLinear.contr_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:26:59.291829+00:00
-- url     : https://prove2.me/theorems/11dcb8e2-572f-4656-8739-5955ed81974e
-- title:
--   Superconn Linear: contr smul
-- statement:
--   The Superconn Linear construction uses the contr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFinsetLinear.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFinsetLinear.lean#L27-L28

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnLinear
variable {m : ℕ}

theorem GlobalTheory.SuperconnLinear.contr_smul (i : Fin m) (c : ℂ) (w : Ext m) : contr i (c • w) = c • contr i w := by sorry
