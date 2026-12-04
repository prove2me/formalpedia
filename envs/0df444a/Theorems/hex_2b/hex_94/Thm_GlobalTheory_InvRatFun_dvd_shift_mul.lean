-- Prove2me | Theorems.hex_2b.hex_94.Thm_GlobalTheory_InvRatFun_dvd_shift_mul
-- name    : GlobalTheory.InvRatFun.dvd_shift_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:40.563867+00:00
-- url     : https://prove2.me/theorems/2b94d52e-4584-5ae6-813a-66bca12519ae
-- title:
--   Inv Rat Fun: dvd shift mul
-- statement:
--   The Inv Rat Fun construction uses the dvd shift mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L72-L79

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.InvRatFun
variable {F : Type} [Field F] [CharZero F]

theorem GlobalTheory.InvRatFun.dvd_shift_mul {s : F ≃+* F} {t : F} {P Q r : F[X]} (hQ : Q ≠ 0)
    (hPQ : Q * shift s t P = shift s t Q * P) (hr : Q ∣ r * P) : Q ∣ shift s t r * P := by sorry
