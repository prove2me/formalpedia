-- Prove2me | solution 1 for GlobalTheory.T.exists_invertible_matrix_last_line_given
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:09:45.486129+00:00
-- url     : https://prove2.me/submissions/a828ef37-6351-4006-ac32-223fca1e9b14

import Mathlib
import Definitions.hex_42.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGiven
import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_d4.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGivenStatement
import Theorems.hex_c0.hex_f2.Thm_GlobalTheory_CompanionTheory_MirFourier_exists_GL_lastRow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (m : ℕ) (a : Fin (m + 1) → k), a ≠ 0 → ∃ g : GL (Fin (m + 1)) k, ∀ j, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) j = a j := by
  first | exact @GlobalTheory.CompanionTheory.MirFourier.exists_GL_lastRow_eq | exact GlobalTheory.CompanionTheory.MirFourier.exists_GL_lastRow_eq | (intros; apply GlobalTheory.CompanionTheory.MirFourier.exists_GL_lastRow_eq <;> assumption)
end _root_.GlobalTheory.T
