-- Prove2me | Theorems.hex_0f.hex_6e.Thm_PositivityTheory_HtPt_Twomega_toOmega_bijective
-- name    : PositivityTheory.HtPt.Twomega.toOmega_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:51:31.003684+00:00
-- url     : https://prove2.me/theorems/0f6eb80a-a3ca-576f-8274-6a2e9ea4049e
-- title:
--   Twomega: to Omega bijective
-- statement:
--   The Twomega construction uses the to Omega bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L184-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L184-L204

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twomega
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
variable {p : ℕ} {O : Type} [CommRing O] {La : Type} [AddCommGroup La]
  {L : Type} [AddCommGroup L] [Module O L] (X : OrdTower p O La L)
variable [Fact p.Prime] {X} {G : PDivGroup p O} {e : ∀ n, G.A n ≃ₐ[O] X.A n} {τ : La →+ G.Tate}

theorem PositivityTheory.HtPt.Twomega.toOmega_bijective (hO : IsAdicComplete (Ideal.span {(p : O)}) O) [Module.Free O L] [Module.Finite O L]
    (hre : X.Realises G e τ) : Function.Bijective (toOmega hre) := by sorry
