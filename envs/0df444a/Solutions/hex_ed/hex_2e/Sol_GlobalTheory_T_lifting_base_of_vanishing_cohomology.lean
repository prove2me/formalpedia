-- Prove2me | solution 1 for GlobalTheory.T.lifting_base_of_vanishing_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:25:58.387685+00:00
-- url     : https://prove2.me/submissions/6c2c7e6a-bc50-425e-af8b-2e3f4f1867cd

import Mathlib
import Definitions.hex_57.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingBaseOfVanishingCohomology
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_72.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingBaseOfVanishingCohomologyStatement
import Theorems.hex_a4.hex_46.Thm_GlobalTheory_CompanionTheory_GE_Step_lifts_zero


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
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), H.IsLB → ∀ {P : X.Modules} (S : ℕ → Subobject P) (hS : ClosedSys I P S) (n : ℤ), Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ (S 0 : X.Modules) H n) 1) → Lifts I H hS n 0 := by
  first | exact @GlobalTheory.CompanionTheory.GE.Step.lifts_zero | exact GlobalTheory.CompanionTheory.GE.Step.lifts_zero | (intros; apply GlobalTheory.CompanionTheory.GE.Step.lifts_zero <;> assumption)
end _root_.GlobalTheory.T
