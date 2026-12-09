-- Prove2me | Theorems.hex_39.hex_7c.Thm_GlobalTheory_ConjPeriodChart_conj_form
-- name    : GlobalTheory.ConjPeriodChart.conj_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:31:39.845945+00:00
-- url     : https://prove2.me/theorems/397c3bc7-1a62-5316-8e7b-92e3b60ef303
-- title:
--   Conj Period Chart: conj form
-- statement:
--   The Conj Period Chart construction uses the conj form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartConjugate.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartConjugate.lean#L68-L70

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_06.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartConjugate
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_18.hex_41.Thm_GlobalTheory_Met_conj_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0 dflat herm)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas IsType IsReal Alt delAt dbarAt)
open GlobalTheory.ConjChart (conjCoord conjPts conjChart)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjPeriodChart

theorem GlobalTheory.ConjPeriodChart.conj_form {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : ∀ i j, starRingEnd ℂ (H i j) = H i j)
    (a b : Fin g → ℂ) : starRingEnd ℂ (HermFrame.form H a b) = HermFrame.form H (star a) (star b) := by sorry
