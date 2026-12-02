-- Prove2me | Theorems.hex_26.hex_65.Thm_GlobalTheory_SemiPosLarge_semipos_add_smul
-- name    : GlobalTheory.SemiPosLarge.semipos_add_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:32.044998+00:00
-- url     : https://prove2.me/theorems/26657147-36d7-5584-84e1-09b2e038472b
-- title:
--   Semi Pos Large: semipos add smul
-- statement:
--   The Semi Pos Large construction uses the semipos add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiposAddSmul.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiposAddSmul.lean#L13-L35

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureLowerBoundOnCoverBallsStatement
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyAtlasBallPartitionCoverStatement
import Definitions.hex_9a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiposAddSmul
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
open GlobalTheory GlobalTheory.SemiPosLarge

theorem GlobalTheory.SemiPosLarge.semipos_add_smul : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ H G : La, (∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < A.leviAt i (A.ph H i) y ξ) → ∃ k0 : ℕ, ∀ k ≥ k0, A.Pos (G + k • H) (fun _ => 0) := by sorry
