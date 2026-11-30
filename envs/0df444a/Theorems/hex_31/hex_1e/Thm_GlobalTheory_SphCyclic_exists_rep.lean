-- Prove2me | Theorems.hex_31.hex_1e.Thm_GlobalTheory_SphCyclic_exists_rep
-- name    : GlobalTheory.SphCyclic.exists_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:05:14.241842+00:00
-- url     : https://prove2.me/theorems/311e7477-bda3-58df-ac48-e92fee2bf649
-- title:
--   Sph Cyclic: exists rep
-- statement:
--   The Sph Cyclic construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrreducibleOfFixedLine.lean#L139-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrreducibleOfFixedLine.lean#L139-L238

import Mathlib
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIntegralGLMulRightComplexProductSigma
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.SphCyclic
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.SphCyclic.exists_rep [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    (K P : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hμ : μ K = 1)
    (hPK : ∀ g, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (ψ : P → ℂ) (δ : P → ℂ) (hδ : ∀ p, conj (ψ p) * ψ p = δ p)
    (φ : G → ℂ) (hφP : ∀ (p : P) x, φ (p * x) = ψ p * φ x) (hφK : ∀ x, ∀ k ∈ K, φ (x * k) = φ x)
    (hφ1 : φ 1 = 1)
    (hinv : ∀ F : G → ℂ, Continuous F → (∀ (p : P) x, F (p * x) = δ p * F x) → ∀ g,
      ∫ x in (K : Set G), F (x * g) ∂μ = ∫ x in (K : Set G), F x ∂μ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (ρ : G →* (V ≃ₗᵢ[ℂ] V)),
      (∀ x, IsOpen {g | ρ g x = x}) ∧
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ v : V, ‖v‖ = 1 ∧ (∀ k ∈ K, ρ k v = v) ∧ ∀ g, inner ℂ v (ρ g v) = ∫ k in (K : Set G), φ (k * g) ∂μ := by sorry
