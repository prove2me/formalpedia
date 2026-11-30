-- Prove2me | Theorems.hex_46.hex_9b.Thm_GlobalTheory_Shin_RegNorm_pow_modEq_pow_mod
-- name    : GlobalTheory.Shin.RegNorm.pow_modEq_pow_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:03.086064+00:00
-- url     : https://prove2.me/theorems/469b0b29-71d4-5a06-a863-0d8073b176ad
-- title:
--   Reg Norm: pow mod Eq pow mod
-- statement:
--   The Reg Norm construction uses the pow mod Eq pow mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlphaKernelDerivativeVanishes.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlphaKernelDerivativeVanishes.lean#L20-L27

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

theorem GlobalTheory.Shin.RegNorm.pow_modEq_pow_mod (q m x : ℕ) (hq : 1 ≤ q) :
    q ^ x ≡ q ^ (x % m) [MOD q ^ m - 1] := by sorry
