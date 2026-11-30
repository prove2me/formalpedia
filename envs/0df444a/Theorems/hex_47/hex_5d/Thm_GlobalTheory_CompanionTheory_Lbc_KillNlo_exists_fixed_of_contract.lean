-- Prove2me | Theorems.hex_47.hex_5d.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_exists_fixed_of_contract
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.exists_fixed_of_contract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:05:49.529369+00:00
-- url     : https://prove2.me/theorems/475d45bf-6c86-5737-ac37-d82cfa20d7c7
-- title:
--   Kill Nlo: exists fixed of contract
-- statement:
--   The Kill Nlo construction uses the exists fixed of contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L15-L21

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_59.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraExtra
import Definitions.hex_d5.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel Filter Topology PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc GlobalTheory.CompanionTheory.Lbc.KillNlo
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.exists_fixed_of_contract [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {K S : Set G} (hK : IsCompact K) (hSK : S ⊆ K) (h1 : (1 : G) ∈ S) {Ψ φ : G → G}
    (hΨ : Continuous Ψ) (hΨS : ∀ x ∈ S, Ψ x ∈ S) (hφS : ∀ x ∈ S, φ x ∈ S)
    (hid : ∀ x y, (Ψ x)⁻¹ * Ψ y = φ (x⁻¹ * y)) {l : ℕ} (hl : 0 < l)
    (hc : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x ∈ S, φ^[l * m] x ∈ U) :
    ∃ v ∈ K, Ψ v = v := by sorry
