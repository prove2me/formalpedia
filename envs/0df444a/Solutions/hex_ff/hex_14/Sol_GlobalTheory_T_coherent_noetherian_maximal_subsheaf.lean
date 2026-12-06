-- Prove2me | solution 1 for GlobalTheory.T.coherent_noetherian_maximal_subsheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:23:22.926439+00:00
-- url     : https://prove2.me/submissions/61d5436f-66ab-4f5c-b55e-d44a4865ab4f

import Mathlib
import Definitions.hex_e8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentNoetherianMaximalSubsheaf
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_31.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentNoetherianMaximalSubsheafStatement
import Theorems.hex_78.hex_a8.Thm_GlobalTheory_CompanionTheory_GE_exists_maximal_qcoh_subobject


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
theorem _root_.solution : ∀ {X : Scheme.{0}} [IsNoetherian X] {P : X.Modules}, IsCoherent P → ∀ F : Set (Subobject P), F.Nonempty → (∀ B ∈ F, (B : X.Modules).IsQuasicoherent) → ∃ M ∈ F, ∀ B ∈ F, M ≤ B → B = M := by
  first | exact @GlobalTheory.CompanionTheory.GE.exists_maximal_qcoh_subobject | exact GlobalTheory.CompanionTheory.GE.exists_maximal_qcoh_subobject | (intros; apply GlobalTheory.CompanionTheory.GE.exists_maximal_qcoh_subobject <;> assumption)
end _root_.GlobalTheory.T
