-- Prove2me | solution 1 for GlobalTheory.T.n0_sub_glue_le_card_mul_sum_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:10:17.252773+00:00
-- url     : https://prove2.me/submissions/aa5d670f-9fa5-4e0b-834f-bf5621697ee1

import Mathlib
import Definitions.hex_33.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqNormSmoothSectionSubGluedLe
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_c4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqNormSmoothSectionSubGluedLeStatement
import Theorems.hex_f7.hex_7f.Thm_GlobalTheory_GlueDist_sq_norm_smoothSection_sub_glued_le
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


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
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (C : Cover A) (la : La) (F0 : ι → Y → ℂ) (u : Fin C.m → V n → ℂ), A.IsSSec (A.kap + la) F0 → (∀ a, DifferentiableOn ℂ (u a) (ball (C.c a) (C.r a))) → n0 A la (F0 - glue C la u) ≤ (C.m : ℝ≥0∞) * ∑ a, ∫⁻ v in ball (C.c a) (C.r a), ENNReal.ofReal (‖F0 (C.idx a) ((A.chart (C.idx a)).symm v) - u a v‖ ^ 2 * Real.exp (-A.ph la (C.idx a) ((A.chart (C.idx a)).symm v))) := by
  first | exact @GlobalTheory.GlueDist.sq_norm_smoothSection_sub_glued_le | exact GlobalTheory.GlueDist.sq_norm_smoothSection_sub_glued_le | (intros; apply GlobalTheory.GlueDist.sq_norm_smoothSection_sub_glued_le <;> assumption)
end _root_.GlobalTheory.T
