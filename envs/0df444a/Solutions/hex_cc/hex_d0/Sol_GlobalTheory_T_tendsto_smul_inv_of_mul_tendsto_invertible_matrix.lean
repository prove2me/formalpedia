-- Prove2me | solution 1 for GlobalTheory.T.tendsto_smul_inv_of_mul_tendsto_invertible_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:20:59.382673+00:00
-- url     : https://prove2.me/submissions/60819462-5146-41a5-bcec-caa5fc2f0c94

import Mathlib
import Definitions.hex_8d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrix
import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_2e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrixStatement
import Theorems.hex_f7.hex_0c.Thm_GlobalTheory_OddFrame_tendsto_smul_inv_of_mul_tendsto_invertible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (r : ℕ) (A U : ℍ → Matrix (Fin r) (Fin r) ℂ) (L : Matrix (Fin r) (Fin r) ℂ) (d : ℍ → ℂ), L.det ≠ 0 → Tendsto (fun τ => A τ * U τ) atImInfty (𝓝 L) → Tendsto (fun τ => d τ • U τ) atImInfty (𝓝 0) → Tendsto (fun τ => d τ • (A τ)⁻¹) atImInfty (𝓝 0) := by
  first | exact @GlobalTheory.OddFrame.tendsto_smul_inv_of_mul_tendsto_invertible | exact GlobalTheory.OddFrame.tendsto_smul_inv_of_mul_tendsto_invertible | (intros; apply GlobalTheory.OddFrame.tendsto_smul_inv_of_mul_tendsto_invertible <;> assumption)
end _root_.GlobalTheory.T
