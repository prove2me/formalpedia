-- Prove2me | Theorems.hex_05.hex_30.Thm_GlobalTheory_LocDivEtale_span_singleton_eq_maximalIdeal_pow
-- name    : GlobalTheory.LocDivEtale.span_singleton_eq_maximalIdeal_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:39.246317+00:00
-- url     : https://prove2.me/theorems/0530ec3b-11f9-5efb-a001-d8edc4b73c9f
-- title:
--   Loc Div Etale: span singleton eq maximal Ideal pow
-- statement:
--   The Loc Div Etale construction uses the span singleton eq maximal Ideal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdMulPowEtaleNbhdZeroLocus.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdMulPowEtaleNbhdZeroLocus.lean#L11-L46

import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_09.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdMulPowEtaleNbhdZeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AffineCurveNbhd
noncomputable section
open GlobalTheory GlobalTheory.LocDivEtale
open IsLocalRing

theorem GlobalTheory.LocDivEtale.span_singleton_eq_maximalIdeal_pow {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] (π : L)
    (hπ : maximalIdeal L = Ideal.span {π}) (x : L) (hx : x ≠ 0) :
    ∃ n : ℕ, Ideal.span {x} = maximalIdeal L ^ n := by sorry
