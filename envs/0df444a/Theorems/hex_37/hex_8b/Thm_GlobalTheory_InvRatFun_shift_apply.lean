-- Prove2me | Theorems.hex_37.hex_8b.Thm_GlobalTheory_InvRatFun_shift_apply
-- name    : GlobalTheory.InvRatFun.shift_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:07.540233+00:00
-- url     : https://prove2.me/theorems/378b71e9-8573-5557-9430-b033bcba623e
-- title:
--   Inv Rat Fun: shift apply
-- statement:
--   The Inv Rat Fun construction uses the shift apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L13-L14

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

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
variable {F : Type} [Field F]

theorem GlobalTheory.InvRatFun.shift_apply (s : F ≃+* F) (t : F) (r : F[X]) :
    shift s t r = (r.map (s : F →+* F)).comp (X + C t) := by sorry
