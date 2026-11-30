-- Prove2me | solution 1 for GlobalTheory.T.intertwiner_matrix_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:09.264069+00:00
-- url     : https://prove2.me/submissions/f86ee1e0-8c2d-4d61-b909-f8220687dc22

import Mathlib
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficientsStatement
import Theorems.hex_40.hex_a4.Thm_GlobalTheory_IntwLeftMul_exists_intertwiner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ) (hbD : ∀ i, b i ∈ D) (f : Fin m → (D →ₗ[ℂ] D)), (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) → (∀ j, ∀ k ∈ K, ∀ u v : D, (v : V) = ρ k u → (f j v : V) = ρ k (f j u)) → ∃ T : EuclideanSpace ℂ (Fin (m * m)) →ₗ[ℂ] V, (∀ k ∈ K, ∀ v, T (leftMul A k v) = ρ k (T v)) ∧ ∑ j, ((f j ⟨b j, hbD j⟩ : D) : V) ∈ LinearMap.range T := by
  first | exact @GlobalTheory.IntwLeftMul.exists_intertwiner | exact GlobalTheory.IntwLeftMul.exists_intertwiner | (intros; apply GlobalTheory.IntwLeftMul.exists_intertwiner <;> assumption)
end _root_.GlobalTheory.T
