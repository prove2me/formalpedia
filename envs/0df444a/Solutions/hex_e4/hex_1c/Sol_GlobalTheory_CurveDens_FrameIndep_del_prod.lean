-- Prove2me | solution 1 for GlobalTheory.CurveDens.FrameIndep.del_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:46.318809+00:00
-- url     : https://prove2.me/submissions/4314af04-04ba-49dc-b3a3-0ba3e223a7e5

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormFrameIndep
import Theorems.hex_97.hex_75.Thm_GlobalTheory_CurveDens_FrameIndep_dR_conj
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
theorem _root_.solution {q f g : E → ℂ} {z : E} (hq : DifferentiableAt ℝ q z) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (ξ : E) :
    del (fun x => g x * conj (f x) * q x) z ξ =
      g z * conj (f z) * del q z ξ + del g z ξ * conj (f z) * q z := by
  have hfR := hf.restrictScalars ℝ
  have hgR := hg.restrictScalars ℝ
  have hz : dbar f z ξ = 0 := by rw [dbar_eq_zero hf]; rfl
  rw [del_mul (a := fun x => g x * conj (f x)) (hgR.fun_mul (dR_conj hfR)) hq,
    del_mul hgR (dR_conj hfR), del_conj, hz, map_zero]
  ring
end GlobalTheory.CurveDens.FrameIndep
