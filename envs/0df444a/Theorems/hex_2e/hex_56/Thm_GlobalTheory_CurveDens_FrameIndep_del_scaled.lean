-- Prove2me | Theorems.hex_2e.hex_56.Thm_GlobalTheory_CurveDens_FrameIndep_del_scaled
-- name    : GlobalTheory.CurveDens.FrameIndep.del_scaled
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:12:25.40594+00:00
-- url     : https://prove2.me/theorems/2e564ee4-0fb7-5626-87d2-b5836391c3a3
-- title:
--   Frame Indep: del scaled
-- statement:
--   The Frame Indep construction uses the del scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngleFormFrameIndep.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngleFormFrameIndep.lean#L42-L60

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormFrameIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CurveDens GlobalTheory.CurveDens.FrameIndep
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.CurveDens.FrameIndep.del_scaled {b c : E → ℝ} {g : E → ℂ} {z : E} (hc : DifferentiableAt ℝ c z) (h0 : 0 < c z)
    (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) (e : b =ᶠ[𝓝 z] fun x => ‖g x‖ ^ 2 * c x) (ξ : E) :
    del (fun x => (Real.log (b x) : ℂ)) z ξ =
      del (fun x => (Real.log (c x) : ℂ)) z ξ + del g z ξ / g z := by sorry
