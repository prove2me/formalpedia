-- Prove2me | Theorems.hex_05.hex_06.Thm_GlobalTheory_GamMul_Uniq_cj_open
-- name    : GlobalTheory.GamMul.Uniq.cj_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:12.519137+00:00
-- url     : https://prove2.me/theorems/0506212d-2aca-571d-9517-aa9807741c73
-- title:
--   Uniq: cj open
-- statement:
--   The Uniq construction uses the cj open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L52-L59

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

theorem GlobalTheory.GamMul.Uniq.cj_open {B P : Subgroup G} {x : G} (hx : x ∈ B)
    (hPo : IsOpen ((Subtype.val : B → G) ⁻¹' P)) :
    IsOpen ((Subtype.val : B → G) ⁻¹' (cj x P)) := by sorry
