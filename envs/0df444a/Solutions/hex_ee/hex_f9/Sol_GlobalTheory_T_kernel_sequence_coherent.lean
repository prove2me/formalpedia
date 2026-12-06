-- Prove2me | solution 1 for GlobalTheory.T.kernel_sequence_coherent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:57:48.192485+00:00
-- url     : https://prove2.me/submissions/f3a183fa-8a3c-4f4f-b078-afe1e6d6c2ae

import Mathlib
import Definitions.hex_cf.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSequenceCoherent
import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_1e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSequenceCoherentStatement
import Theorems.hex_d6.hex_06.Thm_GlobalTheory_CompanionTheory_GE_isCoherent_kerSeq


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
theorem _root_.solution : ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] {k : ℕ} {M : ℕ → X.Modules} {T : Fin k → ∀ e, M e ⟶ M (e + 1)} {d : ℕ}, OpSeq k M T d → ∀ e, IsCoherent (KerSeq.kerSeq T d e) := by
  first | exact @GlobalTheory.CompanionTheory.GE.isCoherent_kerSeq | exact GlobalTheory.CompanionTheory.GE.isCoherent_kerSeq | (intros; apply GlobalTheory.CompanionTheory.GE.isCoherent_kerSeq <;> assumption)
end _root_.GlobalTheory.T
