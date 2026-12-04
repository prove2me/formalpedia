-- Prove2me | Theorems.hex_48.hex_65.Thm_GlobalTheory_T_integer_coboundary_additive_mod_prime_pow
-- name    : GlobalTheory.T.integer_coboundary_additive_mod_prime_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:39:35.594481+00:00
-- url     : https://prove2.me/theorems/4865e2ed-3021-5c83-8ecc-20eb145af643
-- title:
--   T: integer coboundary additive mod prime pow
-- statement:
--   The T construction uses the integer coboundary additive mod prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegerCoboundaryAdditiveModPrimePowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegerCoboundaryAdditiveModPrimePowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegerCoboundaryAdditiveModPrimePow
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegerCoboundaryAdditiveModPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integer_coboundary_additive_mod_prime_pow : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E r : ℕ) (A : Subgroup (L ≃ₐ[K] L)) (x : L) (a : (L ≃ₐ[K] L) → ℤ), p.Prime → 0 < E → OrdIs L p E → (∀ σ ∈ A, ∃ z ∈ 𝒪[L], σ x - x = (a σ : L) + (p : L) ^ r * z) → ∀ σ ∈ A, ∀ τ ∈ A, (p : ℤ) ^ r ∣ a (σ * τ) - a σ - a τ := by sorry
