-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPhi.rowQ_rowEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:01:44.491218+00:00
-- url     : https://prove2.me/submissions/bf773b2a-1055-4aeb-98f2-9850ccf52edf

import Mathlib
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_92.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvMemQOfRowQEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPhi
variable {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.BZPhiPhi
theorem _root_.solution (n : ℕ) (r : Fin (n + 1) → k) (h : (rowMat n r).det ≠ 0) :
    rowQ k n (rowEl n r h) = r := by
  funext j
  show GlobalTheory.CompanionTheory.BZPhiPhi.rowMat n r (Fin.castSucc (Fin.last n)) (Fin.castSucc j) = r j
  rw [GlobalTheory.CompanionTheory.BZPhiPhi.rowMat, Matrix.updateRow_self, Fin.lastCases_castSucc]
end GlobalTheory.CompanionTheory.BZPhiPhi
