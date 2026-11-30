-- Prove2me | Theorems.hex_32.hex_94.Thm_GlobalTheory_CompanionTheory_UnramDual_map_le_one_of_basis
-- name    : GlobalTheory.CompanionTheory.UnramDual.map_le_one_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:59.395666+00:00
-- url     : https://prove2.me/theorems/32944e59-9cb7-4144-8593-700b8f8a0fae
-- title:
--   Unram Dual: map le one of basis
-- statement:
--   The Unram Dual construction uses the map le one of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L121-L138

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E]

theorem GlobalTheory.CompanionTheory.UnramDual.map_le_one_of_basis {n : Type} [Fintype n] (b : Module.Basis n k E)
    (hbi : ∀ i, b i ∈ intO E) (hbr : ∀ x : E, x ∈ intO E ↔ ∀ i, b.repr x i ∈ intO k)
    (τ : E ≃ₐ[k] E) {x : E} (hx : valuation E x ≤ 1) : valuation E (τ x) ≤ 1 := by sorry
