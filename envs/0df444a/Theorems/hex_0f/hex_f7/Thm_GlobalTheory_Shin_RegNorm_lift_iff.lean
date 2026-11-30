-- Prove2me | Theorems.hex_0f.hex_f7.Thm_GlobalTheory_Shin_RegNorm_lift_iff
-- name    : GlobalTheory.Shin.RegNorm.lift_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:36.715924+00:00
-- url     : https://prove2.me/theorems/0ff71c41-6757-49d4-b260-bfd10078f3b6
-- title:
--   Reg Norm: lift iff
-- statement:
--   The Reg Norm construction uses the lift iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlphaKernelDerivativeVanishes.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlphaKernelDerivativeVanishes.lean#L33-L44

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaKernelDerivativeVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.RegNorm

theorem GlobalTheory.Shin.RegNorm.lift_iff (q m l k x y : ℕ) (hq : 0 < q) (hl : 0 < l) :
    (k * ∑ i ∈ Finset.range l, q ^ (m * i)) * x ≡ (k * ∑ i ∈ Finset.range l, q ^ (m * i)) * y
      [MOD (q ^ l) ^ m - 1] ↔ k * x ≡ k * y [MOD q ^ m - 1] := by sorry
