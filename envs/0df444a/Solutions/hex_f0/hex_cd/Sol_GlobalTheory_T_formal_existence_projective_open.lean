-- Prove2me | solution 1 for GlobalTheory.T.formal_existence_projective_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:47.370479+00:00
-- url     : https://prove2.me/submissions/6bab19b7-a08d-4ae0-bd8f-e9d3946221da

import Mathlib
import Definitions.hex_26.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProjectiveOpen
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_51.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProjectiveOpenStatement
import Theorems.hex_f7.hex_13.Thm_GlobalTheory_CompanionTheory_GE_statement_open_projective
import Theorems.hex_6e.hex_34.Thm_P2M_UpperTheory_Reformulated_B_LimitOfFinite_exists_limit_of_finite__77fbe7ded2da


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
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A), IsAdicComplete I A → ∀ {N : ℕ} {Y : Scheme.{0}} (i : Y ⟶ projectiveSpace A N), IsClosedImmersion i → ∀ (O : Y.Opens), letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ i ≫ ProjSpace.toSpecBase A N⟩; Statement I (⊥ : (O : Scheme.{0}).IdealSheafData) := by
  first | exact @GlobalTheory.CompanionTheory.GE.statement_open_projective | exact GlobalTheory.CompanionTheory.GE.statement_open_projective | (intros; apply GlobalTheory.CompanionTheory.GE.statement_open_projective <;> assumption)
end _root_.GlobalTheory.T
