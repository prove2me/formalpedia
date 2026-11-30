-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.det_pM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:56.41196+00:00
-- url     : https://prove2.me/submissions/0ff935fa-6825-4375-a0f1-b487c571036f

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {L : Type} [Field L]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution (a d : GL (Fin n) L) (b : Matrix (Fin n) (Fin n) L) :
    Matrix.GeneralLinearGroup.det (pM a d b) =
      Matrix.GeneralLinearGroup.det a * Matrix.GeneralLinearGroup.det d := by
  ext
  rw [Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply]
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _
end GlobalTheory.CompanionTheory.Jp.Hgt
