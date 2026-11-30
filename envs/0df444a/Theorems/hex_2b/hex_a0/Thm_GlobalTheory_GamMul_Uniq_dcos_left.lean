-- Prove2me | Theorems.hex_2b.hex_a0.Thm_GlobalTheory_GamMul_Uniq_dcos_left
-- name    : GlobalTheory.GamMul.Uniq.dcos_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:24.149176+00:00
-- url     : https://prove2.me/theorems/2ba01211-9b9f-599e-9b2d-58d1b5ad6fdf
-- title:
--   Uniq: dcos left
-- statement:
--   The Uniq construction uses the dcos left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L94-L103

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

theorem GlobalTheory.GamMul.Uniq.dcos_left {N P : Subgroup G} {x u g : G} (hu : u ∈ N) :
    u * g ∈ dcos N P x ↔ g ∈ dcos N P x := by sorry
