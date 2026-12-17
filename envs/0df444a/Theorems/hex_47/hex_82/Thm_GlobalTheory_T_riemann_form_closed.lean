-- Prove2me | Theorems.hex_47.hex_82.Thm_GlobalTheory_T_riemann_form_closed
-- name    : GlobalTheory.T.riemann_form_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:25:57.289514+00:00
-- url     : https://prove2.me/theorems/47829029-e688-56b2-bf7c-d1f0b6a86342
-- title:
--   T: riemann form closed
-- statement:
--   The T construction uses the riemann form closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosedStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosedStatement.lean#L18-L19

import Mathlib
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_9a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosedStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.riemann_form_closed : ∀ (n g : ℕ) (X : V n → Fl g) (α : V n → Alt n) (v : V n), ContDiffAt ℝ ∞ X v → (∀ᶠ u in 𝓝 v, IsType 1 1 (α u) ∧ ∀ ξ ζ : V n, eval₂ (α u) ξ ζ = (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.riem (fderiv ℝ X u ξ) (fderiv ℝ X u ζ) : ℝ)) → delAt α v = 0 ∧ dbarAt α v = 0 := by sorry
