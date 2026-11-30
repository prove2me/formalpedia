-- Prove2me | Theorems.hex_1d.hex_72.Thm_GlobalTheory_T_host_xi_order_bounds
-- name    : GlobalTheory.T.host_xi_order_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:08.485369+00:00
-- url     : https://prove2.me/theorems/1d72ba1a-cb6f-51d7-b7c7-f062c579b45a
-- title:
--   T: host xi order bounds
-- statement:
--   The T construction uses the host xi order bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HostXiOrderBoundsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HostXiOrderBoundsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_cc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HostXiOrderBounds
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HostXiOrderBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open scoped IntermediateField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.host_xi_order_bounds : ∀ (P : Pre) (L : ℝ), HostSz P.host L → Real.log P.restRowsFiniteGroupCard ≤ P.R.f * (P.R.r : ℝ) ^ 2 * (18 * L + 2) ∧ (∀ p ∈ [P.host.pde, P.host.pde'], 0 < xiOrd P.host (P.host.g 0 * P.host.g 1 * p) ∧ Real.log (xiOrd P.host (P.host.g 0 * P.host.g 1 * p)) ≤ 1 + Real.log (classNumber P.host.E) + 2 * P.R.f * (21 * L)) ∧ 8 ≤ P.R.f ∧ 2 * P.R.m ≤ P.R.r := by sorry
