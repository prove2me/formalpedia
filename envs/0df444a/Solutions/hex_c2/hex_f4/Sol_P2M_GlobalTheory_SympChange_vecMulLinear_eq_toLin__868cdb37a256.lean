-- Prove2me | solution 1 for P2M_GlobalTheory_SympChange_vecMulLinear_eq_toLin__868cdb37a256
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:16:22.997412+00:00
-- url     : https://prove2.me/submissions/2a06c857-9ebc-4c5d-806b-cc4fb94ec5ef

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange
namespace GlobalTheory.SympChange
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    Matrix.vecMulLinear A = Matrix.toLin' Aᵀ := by
  ext x i; simp [Matrix.vecMul_transpose, Matrix.mulVec_transpose]
end GlobalTheory.SympChange
