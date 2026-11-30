-- Prove2me | Theorems.hex_27.hex_61.Thm_GlobalTheory_FiniteColim_map_aeval_X
-- name    : GlobalTheory.FiniteColim.map_aeval_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:07.602036+00:00
-- url     : https://prove2.me/theorems/27613874-38d8-52ac-b385-be3dc26b698a
-- title:
--   Finite Colim: map aeval X
-- statement:
--   The Finite Colim construction uses the map aeval X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L143-L149

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial

theorem GlobalTheory.FiniteColim.map_aeval_X {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ : Type} (i : σ)
    (q : Polynomial R) :
    MvPolynomial.map f (Polynomial.aeval (X i : MvPolynomial σ R) q) =
      Polynomial.aeval (X i : MvPolynomial σ S) (q.map f) := by sorry
