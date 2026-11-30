-- Prove2me | Theorems.hex_02.hex_91.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tnorm_mem
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.tnorm_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:04:23.168439+00:00
-- url     : https://prove2.me/theorems/02914ed0-dad2-5d82-8344-e32321104855
-- title:
--   Kill Nlo: tnorm mem
-- statement:
--   The Kill Nlo construction uses the tnorm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L46-L50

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

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.tnorm_mem {H : Subgroup G} {θ : MulAut G} (h : H.map θ.toMonoidHom = H) (i : ℕ) {x : G}
    (hx : x ∈ H) : tnorm θ i x ∈ H := by sorry
