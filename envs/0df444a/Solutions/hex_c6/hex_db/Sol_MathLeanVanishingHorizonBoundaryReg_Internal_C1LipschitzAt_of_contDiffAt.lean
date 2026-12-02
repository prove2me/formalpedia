-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.of_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:19:36.59364+00:00
-- url     : https://prove2.me/submissions/4ebb03b9-eac5-4957-a2d9-2c10668af003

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
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
namespace C1LipschitzAt
theorem _root_.solution {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : C1LipschitzAt f x :=
  ⟨hf.of_le (by norm_num), (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith⟩
end C1LipschitzAt
end MathLeanVanishingHorizonBoundaryReg.Internal
