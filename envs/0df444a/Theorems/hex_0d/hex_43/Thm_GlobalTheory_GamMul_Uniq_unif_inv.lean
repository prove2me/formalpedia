-- Prove2me | Theorems.hex_0d.hex_43.Thm_GlobalTheory_GamMul_Uniq_unif_inv
-- name    : GlobalTheory.GamMul.Uniq.unif_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:48:58.278242+00:00
-- url     : https://prove2.me/theorems/0d43106b-1d90-5ce4-ba11-6bc19172bd40
-- title:
--   Uniq: unif inv
-- statement:
--   The Uniq construction uses the unif inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L366-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L366-L395

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.GamMul.Uniq.unif_inv {F : G → ℂ} (hL : IsLocallyConstant F) {C : Set G} (hC : IsCompact C) :
    ∃ U ∈ nhds (1 : G), ∀ c ∈ C, ∀ k ∈ U, F (c * k) = F c := by sorry
