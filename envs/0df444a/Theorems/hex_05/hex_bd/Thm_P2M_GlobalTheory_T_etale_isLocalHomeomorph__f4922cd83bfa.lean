-- Prove2me | Theorems.hex_05.hex_bd.Thm_P2M_GlobalTheory_T_etale_isLocalHomeomorph__f4922cd83bfa
-- name    : P2M_GlobalTheory_T_etale_isLocalHomeomorph__f4922cd83bfa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:56:15.441436+00:00
-- url     : https://prove2.me/theorems/05bd8e08-cf01-5384-92c0-2e59f409b542
-- title:
--   P2 M Global Theory T etale is Local Homeomorph  f4922cd83bfa: P2 M Global Theory T etale is Local Homeomorph  f4922cd83bfa
-- statement:
--   The P2 M Global Theory T etale is Local Homeomorph  f4922cd83bfa construction uses the P2 M Global Theory T etale is Local Homeomorph  f4922cd83bfa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIsLocalHomeomorphStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIsLocalHomeomorphStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsLocalHomeomorph
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_44.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsLocalHomeomorphStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_etale_isLocalHomeomorph__f4922cd83bfa : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (U : Set Y) (z : Y → V n), Etale A U z → IsLocalHomeomorph (fun y : U => z y) := by sorry

alias «GlobalTheory».«T».«etale_isLocalHomeomorph'» := P2M_GlobalTheory_T_etale_isLocalHomeomorph__f4922cd83bfa
