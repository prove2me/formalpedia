-- Prove2me | solution 1 for GlobalTheory.T.generated_subsheaf_le_ideal_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:57:26.894294+00:00
-- url     : https://prove2.me/submissions/ac31773d-5dee-4430-93cc-1d818970e5b6

import Mathlib
import Definitions.hex_08.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeIdealPower
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_9f.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeIdealPowerStatement
import Theorems.hex_7b.hex_99.Thm_GlobalTheory_CompanionTheory_GE_TwGen_genSub_le_powSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB) {P : X.Modules}, P.IsQuasicoherent → ∀ (n : ℤ) (m : ℕ) (c : Γ(GlobalTheory.twistZ P H n, ⊤)), c ∈ twPow I H n P m → genSub hH n c ≤ powSub I P m := by
  first | exact @GlobalTheory.CompanionTheory.GE.TwGen.genSub_le_powSub | exact GlobalTheory.CompanionTheory.GE.TwGen.genSub_le_powSub | (intros; apply GlobalTheory.CompanionTheory.GE.TwGen.genSub_le_powSub <;> assumption)
end _root_.GlobalTheory.T
