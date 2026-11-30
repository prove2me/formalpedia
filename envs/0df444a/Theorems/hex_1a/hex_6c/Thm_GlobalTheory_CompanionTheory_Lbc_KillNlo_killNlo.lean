-- Prove2me | Theorems.hex_1a.hex_6c.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_killNlo
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.killNlo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:05:53.487134+00:00
-- url     : https://prove2.me/theorems/1a6cd580-6967-5ae6-a089-741421462ac6
-- title:
--   Kill Nlo: kill Nlo
-- statement:
--   The Kill Nlo construction uses the kill Nlo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L222-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L222-L243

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

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.killNlo {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k)
    (hA : admitted k N J θ l) (hT : GoodT k N J θ l t) :
    ∀ a ∈ J ⊓ Nlo k N, ∀ τ ∈ J ⊓ Tor k N, ∃ j ∈ J, ∃ κ ∈ J ⊓ Tor k N,
      j⁻¹ * (t * a * τ) * θ j = t * κ := by sorry
