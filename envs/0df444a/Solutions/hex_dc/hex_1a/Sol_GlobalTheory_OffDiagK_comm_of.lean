-- Prove2me | solution 1 for GlobalTheory.OffDiagK.comm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:50.489434+00:00
-- url     : https://prove2.me/submissions/183df78b-f41c-4251-8d38-8c285aab2850

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Theorems.hex_a8.hex_57.Thm_GlobalTheory_OffDiagK_Jm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.OffDiagK
namespace GlobalTheory.OffDiagK
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (hTF : ∀ a b, ε a = true → ε b = false → M a b = 0)
    (hFT : ∀ a b, ε a = false → ε b = true → M a b = 0) : M * Jm ε = Jm ε * M := by
  ext a b
  rw [Jm_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases ha : ε a <;> cases hb : ε b <;> simp [sgn, ha, hb, hTF a b, hFT a b]
end GlobalTheory.OffDiagK
