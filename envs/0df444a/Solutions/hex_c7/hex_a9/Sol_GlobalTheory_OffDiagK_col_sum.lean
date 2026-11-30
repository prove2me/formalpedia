-- Prove2me | solution 1 for GlobalTheory.OffDiagK.col_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:40.510413+00:00
-- url     : https://prove2.me/submissions/fa0474da-2cc4-4c52-9f49-fd25130ef295

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Theorems.hex_a8.hex_57.Thm_GlobalTheory_OffDiagK_Jm_eq
import Theorems.hex_bb.hex_c1.Thm_P2M_GlobalTheory_OffDiagK_star_mul_self__8cd6e27a1e29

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
    (h : Mᴴ * Jm ε * M = Jm ε) (b : Fin n) :
    ∑ a, sgn ε a * ‖M a b‖ ^ 2 = sgn ε b := by
  have hb := congrFun (congrFun h b) b
  rw [Jm_eq, Matrix.mul_apply] at hb
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hb
  apply Complex.ofReal_injective
  push_cast
  rw [← hb]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_right_comm, star_mul_self']; push_cast; ring
end GlobalTheory.OffDiagK
