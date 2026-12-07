-- Prove2me | Theorems.hex_19.hex_fb.Thm_GlobalTheory_T_isTorsionForm_congr_of_eventuallyEq
-- name    : GlobalTheory.T.isTorsionForm_congr_of_eventuallyEq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:29:41.2132+00:00
-- url     : https://prove2.me/theorems/19fbb313-9e79-5a81-bb24-cec2eabe116c
-- title:
--   T: is Torsion Form congr of eventually Eq
-- statement:
--   The T construction uses the is Torsion Form congr of eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionFormCongrOfEventuallyEqStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionFormCongrOfEventuallyEqStatement.lean#L14-L15

import Mathlib
import Definitions.hex_9c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEq
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTorsionForm_congr_of_eventuallyEq : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ) (τ τ' : E → Matrix (Fin g) (Fin g) ℂ) (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (b : E) (T : Ext (n + n)), τ =ᶠ[𝓝 b] τ' → IsTorsionForm τ M j h β b T → IsTorsionForm τ' M j h β b T := by sorry
