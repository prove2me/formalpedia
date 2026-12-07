-- Prove2me | solution 1 for GlobalTheory.T.graded_pieces_generated_by_ideal_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:22:53.561084+00:00
-- url     : https://prove2.me/submissions/c075236e-538d-43c1-9d38-186a157be0ef

import Mathlib
import Definitions.hex_f9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGenerators
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_8a.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGeneratorsStatement
import Theorems.hex_a8.hex_29.Thm_GlobalTheory_CompanionTheory_GE_Step_span_grT_eq_top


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
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] {P : X.Modules}, P.IsQuasicoherent → ∀ (S : ℕ → Subobject P) (hS : ClosedSys I P S) {k : ℕ} (g : Fin k → A), Ideal.span (Set.range g) = I → ∀ (hr : ∀ i, MapsDown S (toFunctions (X := X) (A := A) ⊤ (g i))) (e : ℕ) (U : X.affineOpens), Submodule.span Γ(X, U) (⋃ i, Set.range ((grT (anti hS) (hr i) e).app U)) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.GE.Step.span_grT_eq_top | exact GlobalTheory.CompanionTheory.GE.Step.span_grT_eq_top | (intros; apply GlobalTheory.CompanionTheory.GE.Step.span_grT_eq_top <;> assumption)
end _root_.GlobalTheory.T
