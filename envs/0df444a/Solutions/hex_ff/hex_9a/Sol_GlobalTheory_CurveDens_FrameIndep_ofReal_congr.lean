-- Prove2me | solution 1 for GlobalTheory.CurveDens.FrameIndep.ofReal_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:33.676805+00:00
-- url     : https://prove2.me/submissions/de730a0e-1bcb-496e-b95f-f871358d8d3d

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormFrameIndep
import Theorems.hex_41.hex_73.Thm_GlobalTheory_CurveDens_FrameIndep_ofReal_norm_sq
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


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
namespace GlobalTheory.CurveDens.FrameIndep
theorem _root_.solution {b c : E → ℝ} {g : E → ℂ} {z : E} (e : b =ᶠ[𝓝 z] fun x => ‖g x‖ ^ 2 * c x) :
    (fun x => (b x : ℂ)) =ᶠ[𝓝 z] fun x => g x * conj (g x) * (c x : ℂ) := by
  filter_upwards [e] with x hx
  rw [hx]; push_cast; rw [ofReal_norm_sq]
end GlobalTheory.CurveDens.FrameIndep
