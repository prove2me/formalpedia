-- Prove2me | Theorems.hex_06.hex_70.Thm_GlobalTheory_CosSqSmooth_contDiffAt_ratio
-- name    : GlobalTheory.CosSqSmooth.contDiffAt_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:30.721802+00:00
-- url     : https://prove2.me/theorems/0670bccc-9a1b-59df-90e7-625a27a0a5eb
-- title:
--   Cos Sq Smooth: cont Diff At ratio
-- statement:
--   The Cos Sq Smooth construction uses the cont Diff At ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianLineIntegral.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianLineIntegral.lean#L22-L29

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_af.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCosSqAngleFunction
import Definitions.hex_73.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLinePullbackForm
import Definitions.hex_9b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineIntegral
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CosSqSmooth
open TopologicalSpace Filter Topology
open scoped ComplexOrder ContDiff

theorem GlobalTheory.CosSqSmooth.contDiffAt_ratio {M : Fin 2 → Fin 2 → ℂ} (hM : (M 1 1).re * (M 0 0).re ≠ 0) :
    ContDiffAt ℝ ∞ ratio M := by sorry
