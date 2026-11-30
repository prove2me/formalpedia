-- Prove2me | Theorems.hex_2c.hex_7d.Thm_GlobalTheory_FiniteOrderUnipotent_end_nsmul_apply
-- name    : GlobalTheory.FiniteOrderUnipotent.end_nsmul_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:56.067563+00:00
-- url     : https://prove2.me/theorems/2c7d21b1-db4a-428e-97e1-e1432d7f2b02
-- title:
--   Finite Order Unipotent: end nsmul apply
-- statement:
--   The Finite Order Unipotent construction uses the end nsmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L14-L14

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.FiniteOrderUnipotent.end_nsmul_apply (n : ℕ) (f : AddMonoid.End A) (x : A) : (n • f) x = n • f x := by sorry
