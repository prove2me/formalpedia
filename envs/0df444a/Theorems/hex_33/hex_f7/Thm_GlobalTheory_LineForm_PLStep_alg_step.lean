-- Prove2me | Theorems.hex_33.hex_f7.Thm_GlobalTheory_LineForm_PLStep_alg_step
-- name    : GlobalTheory.LineForm.PLStep.alg_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:42.594043+00:00
-- url     : https://prove2.me/theorems/33f75355-9c11-5254-a3e0-575007fbc69d
-- title:
--   PLStep: alg step
-- statement:
--   The PLStep construction uses the alg step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullFifth.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullFifth.lean#L65-L72

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFourthStatement
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsFormStatement
import Definitions.hex_61.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineCurvatureStatement
import Definitions.hex_df.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByPartsStatement
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralOfContinuousStatement
import Definitions.hex_30.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogPlusConstantStatement
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCompositionFormStatement
import Definitions.hex_1e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineIntegralStatement
import Definitions.hex_d1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoFlagsSineSquaredIdentityStatement
import Definitions.hex_f1.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineHeightStatement
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineLimitStatement
import Definitions.hex_49.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFifth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PLStep
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.LineForm.PLStep.alg_step (f : M → ℝ) (t : ℝ) (D α ψ : A.Fld) (hpos : ∀ y, 0 < f y + t) :
    (A.fn (fun y => 1 / (f y + t)) * D - A.fn (fun y => 1 / (f y + t) ^ 2) * (A.fn f * (D + A.fn f * α))) * ψ =
      A.fn (fun y => t / (f y + t) ^ 2) * (D + A.fn f * α) * ψ - A.fn (fun y => f y / (f y + t)) * (α * ψ) := by sorry
