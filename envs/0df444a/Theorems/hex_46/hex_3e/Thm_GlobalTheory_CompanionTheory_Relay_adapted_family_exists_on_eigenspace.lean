-- Prove2me | Theorems.hex_46.hex_3e.Thm_GlobalTheory_CompanionTheory_Relay_adapted_family_exists_on_eigenspace
-- name    : GlobalTheory.CompanionTheory.Relay.adapted_family_exists_on_eigenspace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:47.943943+00:00
-- url     : https://prove2.me/theorems/463e2084-017a-52e2-bf45-b2e64127a40a
-- title:
--   Relay: adapted family exists on eigenspace
-- statement:
--   The Relay construction uses the adapted family exists on eigenspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFamilyExistsOnEigenspace.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFamilyExistsOnEigenspace.lean#L6-L7

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_ce.hex_54.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_OrthogonalFamilyAdaptedBasis
import Definitions.hex_4e.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFamilyExistsOnEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.adapted_family_exists_on_eigenspace : ∀ (E L Ψ : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] (V : Type) [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V), 2 * Fintype.card Ψ = Module.finrank ℚ E → (∃ (r : ℕ) (v : Fin r → V), IsOFamily A.ρ A.I v) ∧ ∀ (r : ℕ) (v : Fin r → V), IsOFamily A.ρ A.I v → ∀ s, ∃ (k : ℕ) (q : Fin k → A.Λ), (∀ c, (q c : V) ∈ A.eig s) ∧ A.IsAdapted s v q ∧ r + k = Module.finrank L (eigSp A.ρ (A.σ s)) ∧ A.Bq.rank (A.img s) = k ∧ ∀ ι, 0 < A.gramDet ι q := by sorry
