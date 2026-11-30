-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.tauM_val_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:56:33.195894+00:00
-- url     : https://prove2.me/submissions/83e1a91f-2bfe-4f25-a57b-b125fc1a864d

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_69.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueUpperUnipotentLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
namespace GlobalTheory.CompanionTheory.Jp
theorem _root_.solution {L : Type} [Field L] {n : ℕ} (w : Lˣ) :
    ((tauM (n := n) w : GL (Ix n) L) : Matrix (Ix n) (Ix n) L) =
      fromBlocks 1 0 0 ((w : L) • (1 : Matrix (Fin n) (Fin n) L)) := by
  ext i k
  rcases i with i | i <;> rcases k with k | k <;>
    simp [tauM, pM, scM, Matrix.one_apply, Matrix.diagonal_apply]
end GlobalTheory.CompanionTheory.Jp
