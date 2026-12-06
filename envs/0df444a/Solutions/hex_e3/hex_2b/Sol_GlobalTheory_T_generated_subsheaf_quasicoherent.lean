-- Prove2me | solution 1 for GlobalTheory.T.generated_subsheaf_quasicoherent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:36.73359+00:00
-- url     : https://prove2.me/submissions/1635fa14-578b-4da1-96d8-60dc13b321c0

import Mathlib
import Definitions.hex_42.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafQuasicoherent
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_43.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafQuasicoherentStatement
import Theorems.hex_ff.hex_c4.Thm_GlobalTheory_CompanionTheory_GE_TwGen_isQuasicoherent_genSub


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
theorem _root_.solution : ∀ {X : Scheme.{0}} {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB) {P : X.Modules}, P.IsQuasicoherent → ∀ (n : ℤ) (b : Γ(GlobalTheory.twistZ P H n, ⊤)), (genSub hH n b : X.Modules).IsQuasicoherent := by
  first | exact @GlobalTheory.CompanionTheory.GE.TwGen.isQuasicoherent_genSub | exact GlobalTheory.CompanionTheory.GE.TwGen.isQuasicoherent_genSub | (intros; apply GlobalTheory.CompanionTheory.GE.TwGen.isQuasicoherent_genSub <;> assumption)
end _root_.GlobalTheory.T
