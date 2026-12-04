-- Prove2me | Theorems.hex_2c.hex_82.Thm_GlobalTheory_InvRatFun_fixed_ratio_const_of
-- name    : GlobalTheory.InvRatFun.fixed_ratio_const_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:58:02.702757+00:00
-- url     : https://prove2.me/theorems/2c829935-0f31-5770-9a07-ce2acc5bec0e
-- title:
--   Inv Rat Fun: fixed ratio const of
-- statement:
--   The Inv Rat Fun construction uses the fixed ratio const of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L132-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L132-L187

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

theorem GlobalTheory.InvRatFun.fixed_ratio_const_of {B G : Type} (F : Type) [Field F] [CommRing B] [IsDomain B] [CharZero B] [Algebra B F] [IsFractionRing B F]
    (σ : G → B ≃+* B) (τ : G → B)
    (hτ : ∀ d d' : B, d ≠ 0 → ¬ ∀ g, d * σ g d' - σ g d * d' = d * σ g d * τ g)
    (p q : Polynomial B) (hq : q ≠ 0)
    (hpq : ∀ g, q * (p.map (σ g : B →+* B)).comp (X + C (τ g)) =
      (q.map (σ g : B →+* B)).comp (X + C (τ g)) * p) :
    ∃ d d' : B, d ≠ 0 ∧ C d * p = C d' * q ∧ ∀ g, d * σ g d' = σ g d * d' := by sorry
