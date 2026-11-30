-- Prove2me | Theorems.hex_40.hex_a4.Thm_GlobalTheory_IntwLeftMul_exists_intertwiner
-- name    : GlobalTheory.IntwLeftMul.exists_intertwiner
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:43:13.868214+00:00
-- url     : https://prove2.me/theorems/40a47fe7-4557-4a98-b029-32c34a9f0fdc
-- title:
--   Intw Left Mul: exists intertwiner
-- statement:
--   The Intw Left Mul construction uses the exists intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerMatrixCoefficients.lean#L31-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerMatrixCoefficients.lean#L31-L57

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.IntwLeftMul

theorem GlobalTheory.IntwLeftMul.exists_intertwiner (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (m : ℕ) (b : Fin m → V)
    (A : G → Matrix (Fin m) (Fin m) ℂ) (hbD : ∀ i, b i ∈ D) (f : Fin m → (D →ₗ[ℂ] D)) :
    (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) →
    (∀ j, ∀ k ∈ K, ∀ u v : D, (v : V) = ρ k u → (f j v : V) = ρ k (f j u)) →
    ∃ T : EuclideanSpace ℂ (Fin (m * m)) →ₗ[ℂ] V,
      (∀ k ∈ K, ∀ v, T (leftMul A k v) = ρ k (T v)) ∧
      ∑ j, ((f j ⟨b j, hbD j⟩ : D) : V) ∈ LinearMap.range T := by sorry
