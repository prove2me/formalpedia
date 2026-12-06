-- Prove2me | solution 1 for GlobalTheory.T.lifting_inductive_successive_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:26:18.57961+00:00
-- url     : https://prove2.me/submissions/f803f507-583a-4ae8-9494-e2b6259c9901

import Mathlib
import Definitions.hex_10.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingInductiveSuccessiveApproximation
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_3e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingInductiveSuccessiveApproximationStatement
import Theorems.hex_c1.hex_4c.Thm_GlobalTheory_CompanionTheory_GE_Step_step_of_lifts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), H.IsLB → ∀ {P : X.Modules} (S : ℕ → Subobject P) (hS : ClosedSys I P S) (n : ℤ) (e : ℕ), Lifts I H hS n (e + 1) → ∀ x ∈ twSecs H n (S e), ∃ y ∈ twSecs H n (S (e + 1)), x - y ∈ twPow I H n P (e + 1) := by
  first | exact @GlobalTheory.CompanionTheory.GE.Step.step_of_lifts | exact GlobalTheory.CompanionTheory.GE.Step.step_of_lifts | (intros; apply GlobalTheory.CompanionTheory.GE.Step.step_of_lifts <;> assumption)
end _root_.GlobalTheory.T
