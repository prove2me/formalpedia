-- Prove2me | solution 1 for GlobalTheory.TriFrame.gl_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:38:11.895785+00:00
-- url     : https://prove2.me/submissions/8cc8c17a-4f8c-4170-b01d-70d5af14856b

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodular
import Theorems.hex_1d.hex_7a.Thm_GlobalTheory_TriFrame_matNorm_mul_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.TriFrame
open GlobalTheory GlobalTheory.TriFrame
namespace GlobalTheory.TriFrame
theorem _root_.solution : ∀ {C : Type} [NormedField C] [IsUltrametricDist C] {r : ℕ} (Q Q' N : Matrix (Fin r) (Fin r) C),
    Q' * Q = 1 → (∀ l k, ‖Q l k‖ ≤ 1) → (∀ l k, ‖Q' l k‖ ≤ 1) → ∀ i, matNorm (Q * N) i = matNorm N i :=
  fun Q Q' N hQQ hQ hQ' i => matNorm_mul_of_integral Q Q' N hQQ hQ hQ' i
end GlobalTheory.TriFrame
