-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualPointsOfPlane_eval__formPoly_b2721da1c34e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T04:01:21.493437+00:00
-- url     : https://prove2.me/submissions/e678484d-f7d5-4e42-8f7c-63b2af993978

import Mathlib
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualProjApply
import Definitions.hex_ad.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPtsOfPlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial Matrix NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualPointsOfPlane
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F : HermLattice K i}
  {T : Type} [Fintype T] [DecidableEq T]
omit [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.DualPointsOfPlane
theorem _root_.solution (b : Module.Basis T ℤ (dualLattice F)) (σ : K →+* ℂ) (v : Fin i → ℂ)
    (p : Σ _ : Unit, T) :
    eval₂Hom σ v (formPoly b p) = dualPlanePt b σ v p := by
  simp [formPoly, dualPlanePt]
end GroundTheory.Heights₂.Heights.DualPointsOfPlane
