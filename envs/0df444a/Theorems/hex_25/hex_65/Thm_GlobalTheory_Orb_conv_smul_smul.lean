-- Prove2me | Theorems.hex_25.hex_65.Thm_GlobalTheory_Orb_conv_smul_smul
-- name    : GlobalTheory.Orb.conv_smul_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:35.716004+00:00
-- url     : https://prove2.me/theorems/25653c5c-a0a0-5f2d-a395-2d97d0138b80
-- title:
--   Orb: conv smul smul
-- statement:
--   The Orb construction uses the conv smul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L193-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L193-L196

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ]

theorem GlobalTheory.Orb.conv_smul_smul (a b : ℂ) (f f' : G → ℂ) : conv μ (a • f) (b • f') = (a * b) • conv μ f f' := by sorry
