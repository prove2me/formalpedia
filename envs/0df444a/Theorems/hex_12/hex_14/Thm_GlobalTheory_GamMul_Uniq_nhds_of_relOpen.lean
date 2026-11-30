-- Prove2me | Theorems.hex_12.hex_14.Thm_GlobalTheory_GamMul_Uniq_nhds_of_relOpen
-- name    : GlobalTheory.GamMul.Uniq.nhds_of_relOpen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:23.637124+00:00
-- url     : https://prove2.me/theorems/1214ac75-c955-5eec-92e1-38e1ed57b0e3
-- title:
--   Uniq: nhds of rel Open
-- statement:
--   The Uniq construction uses the nhds of rel Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L26-L33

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

theorem GlobalTheory.GamMul.Uniq.nhds_of_relOpen {B P : Subgroup G} (hPo : IsOpen ((Subtype.val : B → G) ⁻¹' P)) :
    ∃ U ∈ nhds (1 : G), ∀ y ∈ B, y ∈ U → y ∈ P := by sorry
