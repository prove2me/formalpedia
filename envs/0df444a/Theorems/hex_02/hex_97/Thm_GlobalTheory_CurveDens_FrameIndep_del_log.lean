-- Prove2me | Theorems.hex_02.hex_97.Thm_GlobalTheory_CurveDens_FrameIndep_del_log
-- name    : GlobalTheory.CurveDens.FrameIndep.del_log
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:03.928639+00:00
-- url     : https://prove2.me/theorems/0297cec4-f45e-52ab-9232-21925602b933
-- title:
--   Frame Indep: del log
-- statement:
--   The Frame Indep construction uses the del log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngleFormFrameIndep.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngleFormFrameIndep.lean#L29-L31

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

theorem GlobalTheory.CurveDens.FrameIndep.del_log {t : E → ℝ} {z : E} (ht : DifferentiableAt ℝ t z) (h0 : 0 < t z) (ξ : E) :
    del (fun x => (Real.log (t x) : ℂ)) z ξ = ((t z : ℂ))⁻¹ * del (fun x => (t x : ℂ)) z ξ := by sorry
