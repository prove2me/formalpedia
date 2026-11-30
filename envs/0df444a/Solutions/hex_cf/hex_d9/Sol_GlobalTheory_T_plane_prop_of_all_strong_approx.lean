-- Prove2me | solution 1 for GlobalTheory.T.plane_prop_of_all_strong_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:31:10.292213+00:00
-- url     : https://prove2.me/submissions/dbfeba5e-a834-47a7-a017-4382f254a2c1

import Mathlib
import Definitions.hex_b9.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlanePropOfAllStrongApprox
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_7d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlanePropOfAllStrongApproxStatement
import Theorems.hex_b7.hex_57.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_plane_prop_of_strong_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ β : F, β ≠ 0 → HermitianPlaneStrongApprox σ β) → Sa2.PropPlane := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.OfTwo.plane_prop_of_strong_approx | exact GlobalTheory.CompanionTheory.PlaneSA.OfTwo.plane_prop_of_strong_approx | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.OfTwo.plane_prop_of_strong_approx <;> assumption)
end _root_.GlobalTheory.T
