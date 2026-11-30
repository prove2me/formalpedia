-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.det_tauM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:06:41.34164+00:00
-- url     : https://prove2.me/submissions/47e5b94f-3105-4b49-9360-87c4679b4d56

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
import Theorems.hex_ea.hex_8d.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_det_pM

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
theorem _root_.solution (w : Lˣ) : Matrix.GeneralLinearGroup.det (tauM (n := n) w) = w ^ n := by
  unfold GlobalTheory.CompanionTheory.Jp.tauM
  rw [GlobalTheory.CompanionTheory.Jp.Hgt.det_pM, map_one, one_mul]
  ext
  simp [GlobalTheory.CompanionTheory.Jp.scM, Matrix.GeneralLinearGroup.val_det_apply, Matrix.scalar_apply,
    Matrix.det_diagonal]
end GlobalTheory.CompanionTheory.Jp.Hgt
