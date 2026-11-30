-- Prove2me | Theorems.hex_2c.hex_27.Thm_PositivityTheory_HtPt_Twomega_cong_iff
-- name    : PositivityTheory.HtPt.Twomega.cong_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:27.01274+00:00
-- url     : https://prove2.me/theorems/2c2731f7-2e1f-584b-a135-b8468babe035
-- title:
--   Twomega: cong iff
-- statement:
--   The Twomega construction uses the cong iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L14-L24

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
variable {p : ℕ} {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

theorem PositivityTheory.HtPt.Twomega.cong_iff {ι : Type} [Finite ι] (b : Module.Basis ι O M) (n : ℕ) (w w' : M) :
    (∃ u : M, w' = w + (p ^ n) • u) ↔ ∀ i, (p : O) ^ n ∣ b.equivFun w' i - b.equivFun w i := by sorry
