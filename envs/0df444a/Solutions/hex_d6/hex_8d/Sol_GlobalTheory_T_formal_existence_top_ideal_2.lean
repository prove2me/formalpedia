-- Prove2me | solution 2 for GlobalTheory.T.formal_existence_top_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:43.572694+00:00
-- url     : https://prove2.me/submissions/12d0e0b3-9a15-42a4-90b6-e2058e814304

import Mathlib
import Definitions.hex_48.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceTopIdeal
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_08.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceTopIdealStatement
import Theorems.hex_ef.hex_03.Thm_GlobalTheory_CompanionTheory_GE_Unit_statement_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))], Statement I (⊤ : X.IdealSheafData) := by
  first | exact @GlobalTheory.CompanionTheory.GE.Unit.statement_top | exact GlobalTheory.CompanionTheory.GE.Unit.statement_top | (intros; apply GlobalTheory.CompanionTheory.GE.Unit.statement_top <;> assumption)
end _root_.GlobalTheory.T
