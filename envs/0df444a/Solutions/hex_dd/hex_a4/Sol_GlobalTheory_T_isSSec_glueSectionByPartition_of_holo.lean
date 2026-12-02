-- Prove2me | solution 1 for GlobalTheory.T.isSSec_glueSectionByPartition_of_holo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:04:57.101878+00:00
-- url     : https://prove2.me/submissions/e55253bc-abeb-4fb1-9d3c-854cd2b9ee24

import Mathlib
import Definitions.hex_be.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSSecGlueSectionByPartitionOfHolo
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSSecGlueSectionByPartitionOfHoloStatement
import Theorems.hex_b6.hex_65.Thm_GlobalTheory_OTY_glue_isSSec_of_holo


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (C : Cover A) (la : La) (u : Fin C.m → V n → ℂ), (∀ a, DifferentiableOn ℂ (u a) (ball (C.c a) (C.r a))) → A.IsSSec (A.kap + la) (glue C la u) := by
  first | exact @GlobalTheory.OTY.glue_isSSec_of_holo | exact GlobalTheory.OTY.glue_isSSec_of_holo | (intros; apply GlobalTheory.OTY.glue_isSSec_of_holo <;> assumption)
end _root_.GlobalTheory.T
