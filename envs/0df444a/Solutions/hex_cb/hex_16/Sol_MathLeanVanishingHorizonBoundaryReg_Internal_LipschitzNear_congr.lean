-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:19:34.607663+00:00
-- url     : https://prove2.me/submissions/437493dc-6ee3-4b31-b270-5d43b9a45359

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz

set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
namespace LipschitzNear
theorem _root_.solution {f g : E → F} {x : E} (hf : LipschitzNear f x)
    (h : f =ᶠ[𝓝 x] g) : LipschitzNear g x := by
  obtain ⟨K, S, hS, hf⟩ := hf
  refine ⟨K, S ∩ {y | f y = g y}, inter_mem hS h, ?_⟩
  intro y hy z hz
  rw [← hy.2, ← hz.2]
  exact hf hy.1 hz.1
end LipschitzNear
end MathLeanVanishingHorizonBoundaryReg.Internal
