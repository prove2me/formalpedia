-- Prove2me | Theorems.hex_0e.hex_c4.Thm_GlobalTheory_SphCyclic_irreducible_of_fixed_line
-- name    : GlobalTheory.SphCyclic.irreducible_of_fixed_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:05:27.045258+00:00
-- url     : https://prove2.me/theorems/0ec4cf5d-e791-5834-9af2-7a06eddbe758
-- title:
--   Sph Cyclic: irreducible of fixed line
-- statement:
--   The Sph Cyclic construction uses the irreducible of fixed line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrreducibleOfFixedLine.lean#L13-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrreducibleOfFixedLine.lean#L13-L80

import Mathlib
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIntegralGLMulRightComplexProductSigma
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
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

theorem GlobalTheory.SphCyclic.irreducible_of_fixed_line {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (hsm : ∀ x, IsOpen {g | ρ g x = x}) (v : V) (hv : ∀ k ∈ K, ρ k v = v)
    (hcyc : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤)
    (hline : ∀ x, (∀ k ∈ K, ρ k x = x) → ∃ c : ℂ, x = c • v)
    (W : Submodule ℂ V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) : W = ⊥ ∨ W = ⊤ := by sorry
