-- Prove2me | Theorems.hex_16.hex_8e.Thm_GlobalTheory_PsChar_isPsChar_trace
-- name    : GlobalTheory.PsChar.isPsChar_trace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:07:34.640411+00:00
-- url     : https://prove2.me/theorems/168e759e-b639-5951-801a-7558101313e8
-- title:
--   Ps Char: is Ps Char trace
-- statement:
--   The Ps Char construction uses the is Ps Char trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetSuccEqSubSumUpdateRow.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetSuccEqSubSumUpdateRow.lean#L68-L76

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_b8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetSuccEqSubSumUpdateRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
open Matrix

theorem GlobalTheory.PsChar.isPsChar_trace (M A : Type) [Monoid M] [CommRing A] (n : ℕ) (r : M →* Matrix (Fin n) (Fin n) A) :
    IsPsChar n (fun g => (r g).trace) := by sorry
