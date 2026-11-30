-- Prove2me | Theorems.hex_07.hex_f1.Thm_GlobalTheory_TameDifferent_trace_quotient_pow
-- name    : GlobalTheory.TameDifferent.trace_quotient_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:17.155864+00:00
-- url     : https://prove2.me/theorems/07f1f947-500c-5904-8521-43f5d49ad554
-- title:
--   Tame Different: trace quotient pow
-- statement:
--   The Tame Different construction uses the trace quotient pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdDifferentIdealIffPowSuccDvdMap.lean#L47-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdDifferentIdealIffPowSuccDvdMap.lean#L47-L152

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.TameDifferent

theorem GlobalTheory.TameDifferent.trace_quotient_pow {k B : Type*} [Field k] [CommRing B] [IsDedekindDomain B]
    (P : Ideal B) [P.IsMaximal] (hP : P ≠ ⊥) (e : ℕ)
    [Algebra k (B ⧸ P ^ (e + 1))] [Algebra k (B ⧸ P)] [Module.Finite k (B ⧸ P ^ (e + 1))]
    (h : ∀ c : k, Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero e))
      (algebraMap k (B ⧸ P ^ (e + 1)) c) = algebraMap k (B ⧸ P) c) (x : B) :
    Algebra.trace k (B ⧸ P ^ (e + 1)) (Ideal.Quotient.mk _ x) =
      (e + 1 : k) * Algebra.trace k (B ⧸ P) (Ideal.Quotient.mk _ x) := by sorry
