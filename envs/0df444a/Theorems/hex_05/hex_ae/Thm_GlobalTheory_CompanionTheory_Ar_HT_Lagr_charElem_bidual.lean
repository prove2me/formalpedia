-- Prove2me | Theorems.hex_05.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_charElem_bidual
-- name    : GlobalTheory.CompanionTheory.Ar.HT.Lagr.charElem_bidual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:54.404411+00:00
-- url     : https://prove2.me/theorems/05ae2984-d395-54e4-abde-3e53b6e3019a
-- title:
--   Lagr: char Elem bidual
-- statement:
--   The Lagr construction uses the char Elem bidual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L103-L106

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.HT.Lagr.charElem_bidual (G : PDivGroup p O) (t : G.Tate) (n : ℕ) :
    charElem (G := G.dual) (tateMap G G.dual.dual O G.bidual.hom t) n =
      toConv (t.pt n).toLinearMap := by sorry
