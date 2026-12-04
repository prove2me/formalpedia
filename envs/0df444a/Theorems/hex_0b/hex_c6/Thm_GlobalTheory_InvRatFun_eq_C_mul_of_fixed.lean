-- Prove2me | Theorems.hex_0b.hex_c6.Thm_GlobalTheory_InvRatFun_eq_C_mul_of_fixed
-- name    : GlobalTheory.InvRatFun.eq_C_mul_of_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:41.704636+00:00
-- url     : https://prove2.me/theorems/0bc62593-8f06-59e7-af97-52d20de3d520
-- title:
--   Inv Rat Fun: eq C mul of fixed
-- statement:
--   The Inv Rat Fun construction uses the eq C mul of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L81-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L81-L126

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

theorem GlobalTheory.InvRatFun.eq_C_mul_of_fixed {ι : Type} (s : ι → F ≃+* F) (t : ι → F)
    (h : ¬ ∃ f : F, ∀ g, s g f - f = t g) (P Q : F[X]) (hQ : Q ≠ 0)
    (hPQ : ∀ g, Q * shift (s g) (t g) P = shift (s g) (t g) Q * P) :
    ∃ c : F, P = C c * Q ∧ ∀ g, s g c = c := by sorry
