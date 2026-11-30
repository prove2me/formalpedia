-- Prove2me | Theorems.hex_22.hex_25.Thm_GlobalTheory_SuperconnLinear_wedge_smul
-- name    : GlobalTheory.SuperconnLinear.wedge_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:29:22.385199+00:00
-- url     : https://prove2.me/theorems/222551e7-4655-4a84-94d1-53b20ab5c391
-- title:
--   Superconn Linear: wedge smul
-- statement:
--   The Superconn Linear construction uses the wedge smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFinsetLinear.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFinsetLinear.lean#L21-L22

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

theorem GlobalTheory.SuperconnLinear.wedge_smul (i : Fin m) (c : ℂ) (w : Ext m) : wedge i (c • w) = c • wedge i w := by sorry
