-- Prove2me | Theorems.hex_10.hex_b7.Thm_GlobalTheory_FiniteHermitian_card_quot_lt
-- name    : GlobalTheory.FiniteHermitian.card_quot_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:33:58.36023+00:00
-- url     : https://prove2.me/theorems/10b751c8-6681-5d31-a9fa-59c9889def96
-- title:
--   Finite Hermitian: card quot lt
-- statement:
--   The Finite Hermitian construction uses the card quot lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L149-L157

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian

theorem GlobalTheory.FiniteHermitian.card_quot_lt {R : Type} [CommRing R] [Finite R] (e : R) (he : e ≠ 0) :
    Nat.card (R ⧸ Ideal.span {e}) < Nat.card R := by sorry
