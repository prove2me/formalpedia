-- Prove2me | Theorems.hex_35.hex_1f.Thm_UpperTheory_Dv_CoinvFin_exists_finiteDimensional
-- name    : UpperTheory.Dv.CoinvFin.exists_finiteDimensional
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:40.241321+00:00
-- url     : https://prove2.me/theorems/351fe710-92f8-5d7b-883b-4400c8dd7b10
-- title:
--   Coinv Fin: exists finite Dimensional
-- statement:
--   The Coinv Fin construction uses the exists finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L166-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L166-L209

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
open UpperTheory UpperTheory.Dv UpperTheory.Dv.CoinvFin

theorem UpperTheory.Dv.CoinvFin.exists_finiteDimensional {G₁ G₂ V S X J : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup X] [Module ℂ X] [Finite J]
    (π : Representation ℂ G₂ V) (ω₁ : Representation ℂ G₁ S) (ω₂ : Representation ℂ G₂ S) (ζ : Representation ℂ G₁ X)
    (b : V →ₗ[ℂ] S →ₗ⋆[ℂ] X) (D : J → Submodule ℂ S) (hπ : IsAdmissible π)
    (hD : ∀ j g, ∀ Ψ ∈ D j, ω₁ g Ψ ∈ D j) (eq1 : ∀ g u Ψ, ζ g (b u Ψ) = b u (ω₁ g Ψ))
    (eq2 : ∀ h u Ψ, b (π h u) (ω₂ h Ψ) = b u Ψ)
    (sm1 : ∀ j, ∀ Ψ ∈ D j, IsOpen (stab ω₁ Ψ : Set G₁)) (sm2 : ∀ j, ∀ Ψ ∈ D j, IsOpen (stab ω₂ Ψ : Set G₂))
    (K₂ : Subgroup G₂) (o₂ : IsOpen (K₂ : Set G₂)) (c₂ : IsCompact (K₂ : Set G₂)) (K : Subgroup G₁) (c : IsCompact (K : Set G₁))
    (hgen : ∀ j, ∃ A : Set S, A.Finite ∧ (∀ a ∈ A, a ∈ D j) ∧
      ∀ Ψ ∈ D j, (∀ k ∈ K, ω₁ k Ψ = Ψ) → Ψ ∈ Submodule.span ℂ {x | ∃ a ∈ A, ∃ h, x = ω₂ h a}) :
    ∃ W₀ : Submodule ℂ X, FiniteDimensional ℂ W₀ ∧
      ∀ φ ∈ Submodule.span ℂ {y | ∃ j u, ∃ Ψ ∈ D j, y = b u Ψ}, (∀ k ∈ K, ζ k φ = φ) → φ ∈ W₀ := by sorry
