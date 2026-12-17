-- Prove2me | Theorems.hex_2b.hex_ab.Thm_GlobalTheory_ChernPull_coe_matForm
-- name    : GlobalTheory.ChernPull.coe_matForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:01:24.068601+00:00
-- url     : https://prove2.me/theorems/2bab2dd4-afd4-513d-a9c2-5bffbad2d5ce
-- title:
--   Chern Pull: coe mat Form
-- statement:
--   The Chern Pull construction uses the coe mat Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernFormPullback.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernFormPullback.lean#L18-L21

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_fb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartCombinationPower
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChartMetricBlockForm
import Definitions.hex_27.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullback
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.Points GlobalTheory.ChernTop GlobalTheory.HermFrame
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.ChernPull
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GlobalTheory.GoodMetric (coordVec)

theorem GlobalTheory.ChernPull.coe_matForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (matForm n M : Alt n) = kappa • ∑ a, ∑ b, M a b • (dz a * dzb b) := by sorry
