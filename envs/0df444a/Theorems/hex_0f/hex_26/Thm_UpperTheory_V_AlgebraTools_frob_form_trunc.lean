-- Prove2me | Theorems.hex_0f.hex_26.Thm_UpperTheory_V_AlgebraTools_frob_form_trunc
-- name    : UpperTheory.V.AlgebraTools.frob_form_trunc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:10.341437+00:00
-- url     : https://prove2.me/theorems/0f26d366-1f2b-4cfb-a572-4c4ea4d5ef0e
-- title:
--   Algebra Tools: frob form trunc
-- statement:
--   The Algebra Tools construction uses the frob form trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/FrobFormTrunc.lean#L5-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/FrobFormTrunc.lean#L5-L73

import Mathlib
import Definitions.hex_04.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_FrobFormTrunc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.frob_form_trunc :
    ∀ {k : Type} [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Algebra (ZMod l) k] (m : ℕ), ∃ lam : (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (m + 1)}) →+ ZMod l, (∀ f, lam (Ideal.Quotient.mk _ f) = Algebra.trace (ZMod l) k (PowerSeries.coeff m f)) ∧ (∀ x, (∀ y, lam (x * y) = 0) → x = 0) ∧ Finite (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (m + 1)}) := by sorry
