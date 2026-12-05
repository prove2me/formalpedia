-- Prove2me | solution 1 for GlobalTheory.HermFrame.mdel_coordMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:56:03.80742+00:00
-- url     : https://prove2.me/submissions/475a6907-03a6-49c6-bc10-99398ab787f4

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_7e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInvOneSubConjMulTransposeAtZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.HermFrame
open Matrix Filter Topology
variable {n : ℕ} {a b : Type*}
namespace GlobalTheory.HermFrame
theorem _root_.solution (f : a → b → Fin n) (w ξ : ReciprocityTheory.L2DbarEstimates.V n) :
    mdel (fun u : ReciprocityTheory.L2DbarEstimates.V n => Matrix.of fun i j => u (f i j)) w ξ =
      Matrix.of fun i j => ξ (f i j) := by
  ext i j
  let L : ReciprocityTheory.L2DbarEstimates.V n →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (f i j)
  change del L w ξ = L ξ
  rw [del_eq_fderiv L.differentiableAt, L.fderiv]
end GlobalTheory.HermFrame
