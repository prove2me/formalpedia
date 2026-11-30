-- Prove2me | Theorems.hex_34.hex_6f.Thm_GlobalTheory_exists_equivariant_mem_subalgebra_of_compact
-- name    : GlobalTheory.exists_equivariant_mem_subalgebra_of_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:16.145189+00:00
-- url     : https://prove2.me/theorems/346f7d70-be26-5e53-b1f9-5dde7bae7e94
-- title:
--   Global Theory: exists equivariant mem subalgebra of compact
-- statement:
--   The Global Theory construction uses the exists equivariant mem subalgebra of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRep.lean#L53-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRep.lean#L53-L171

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.exists_equivariant_mem_subalgebra_of_compact :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (Q : Subgroup G), IsCompact (Q : Set G) →
    ∀ (d : ℕ) (ρ : Q →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ → ∀ A : Subalgebra ℂ (G → ℂ), (∀ f ∈ A, Continuous f) → (∀ f ∈ A, star f ∈ A) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
      (∀ f ∈ A, ∃ V : Submodule ℂ (G → ℂ), FiniteDimensional ℂ V ∧ f ∈ V ∧ (∀ w ∈ V, w ∈ A) ∧ ∀ w ∈ V, ∀ q ∈ Q, (fun g => w (q * g)) ∈ V) →
      ∀ v : Fin d → ℂ, ∃ f : Fin d → G → ℂ, (∀ i, f i ∈ A) ∧ (∀ i, f i 1 = v i) ∧
        ∀ (q : Q) (g : G), (fun i => f i ((q : G) * g)) = Matrix.mulVec (ρ q) (fun i => f i g) := by sorry
