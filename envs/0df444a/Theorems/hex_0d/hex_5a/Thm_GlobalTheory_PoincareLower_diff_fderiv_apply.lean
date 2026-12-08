-- Prove2me | Theorems.hex_0d.hex_5a.Thm_GlobalTheory_PoincareLower_diff_fderiv_apply
-- name    : GlobalTheory.PoincareLower.diff_fderiv_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:41:33.038839+00:00
-- url     : https://prove2.me/theorems/0d5a3514-c58d-50f5-b554-479d111c8c11
-- title:
--   Poincare Lower: diff fderiv apply
-- statement:
--   The Poincare Lower construction uses the diff fderiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BetaLowerAndSmul.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BetaLowerAndSmul.lean#L17-L19

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.PoincareLower
open Topology Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.PoincareLower.diff_fderiv_apply {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) (a : E) :
    DifferentiableAt ℝ (fun v => fderiv ℝ F v a) x := by sorry
