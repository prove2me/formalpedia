-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:21.324161+00:00
-- url     : https://prove2.me/submissions/5a8caca8-0088-4486-b6e3-4ee6b639fb85

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz
import Theorems.hex_cb.hex_16.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_congr
import Theorems.hex_61.hex_85.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_prod
import Theorems.hex_79.hex_b9.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_comp
import Theorems.hex_ba.hex_9c.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_congr

set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
namespace C1LipschitzAt
theorem _root_.solution {f : E → F} {g : E → G} {x : E}
    (hf : C1LipschitzAt f x) (hg : C1LipschitzAt g x) :
    C1LipschitzAt (fun y ↦ (f y, g y)) x := by
  refine ⟨hf.contDiffAt.prodMk hg.contDiffAt, ?_⟩
  let P : (E →L[ℝ] F) × (E →L[ℝ] G) ≃ₗᵢ[ℝ] E →L[ℝ] F × G :=
    ContinuousLinearMap.prodₗᵢ ℝ
  have hP : LipschitzNear P (fderiv ℝ f x, fderiv ℝ g x) :=
    ⟨1, univ, univ_mem, P.lipschitz.lipschitzOnWith⟩
  have h := hP.comp (f := fun y ↦ (fderiv ℝ f y, fderiv ℝ g y)) (x := x)
    (hf.derivative.prod hg.derivative)
    (hf.contDiffAt.continuousAt_fderiv (by simp) |>.prodMk
      (hg.contDiffAt.continuousAt_fderiv (by simp)))
  apply h.congr
  filter_upwards [hf.contDiffAt.eventually (by simp),
    hg.contDiffAt.eventually (by simp)] with y hy hy'
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hy'.differentiableAt (by simp)).hasFDerivAt).fderiv.symm
end C1LipschitzAt
end MathLeanVanishingHorizonBoundaryReg.Internal
