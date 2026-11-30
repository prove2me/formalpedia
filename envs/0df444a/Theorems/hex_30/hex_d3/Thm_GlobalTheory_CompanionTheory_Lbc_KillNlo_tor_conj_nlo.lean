-- Prove2me | Theorems.hex_30.hex_d3.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tor_conj_nlo
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.tor_conj_nlo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:05:54.580165+00:00
-- url     : https://prove2.me/theorems/30d313d9-14c1-59bb-9c42-58419c4f00f4
-- title:
--   Kill Nlo: tor conj nlo
-- statement:
--   The Kill Nlo construction uses the tor conj nlo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L215-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L215-L220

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.tor_conj_nlo (N : ℕ) : ∀ s ∈ Tor k N, ∀ n ∈ Nlo k N, s⁻¹ * n * s ∈ Nlo k N := by sorry
