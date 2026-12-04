-- Prove2me | Theorems.hex_00.hex_c9.Thm_GlobalTheory_norm_sub_sq_le_of_split
-- name    : GlobalTheory.norm_sub_sq_le_of_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:33:23.460108+00:00
-- url     : https://prove2.me/theorems/00c93932-98f4-5b0a-9724-845bdee85ec9
-- title:
--   Global Theory: norm sub sq le of split
-- statement:
--   The Global Theory construction uses the norm sub sq le of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2ExtensionEtaleCoordinatesFiniteZeros.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2ExtensionEtaleCoordinatesFiniteZeros.lean#L18-L23

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_e5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHolomorphicExtensionNearZerosStatement
import Definitions.hex_64.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCutoffSlopeThreeQuartersStatement
import Definitions.hex_19.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableNsqExtendAndPsiStatement
import Definitions.hex_db.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedEstimateEtalePartManifoldStatement
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionAcrossHypersurfaceValuesAtZerosStatement
import Definitions.hex_0a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSublevelTailLeOfFiniteStatement
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureComplNonvanishingSetEqZeroOfDenseStatement
import Definitions.hex_85.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionEtaleCoordinatesFiniteZeros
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
open GlobalTheory

theorem GlobalTheory.norm_sub_sq_le_of_split (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 32 / 31 * ‖v‖ ^ 2 + 32 * ‖u‖ ^ 2 := by sorry
