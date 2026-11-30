-- Prove2me | Theorems.hex_3d.hex_a1.Thm_UpperTheory_GalS_Dbl_hankel_ne
-- name    : UpperTheory.GalS.Dbl.hankel_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:36.098299+00:00
-- url     : https://prove2.me/theorems/3da19e47-e82e-4a0c-9151-c3007cf3227e
-- title:
--   Dbl: hankel ne
-- statement:
--   The Dbl construction uses the hankel ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L84-L89

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix

theorem UpperTheory.GalS.Dbl.hankel_ne {k : Type} [Field k] {n : ℕ} (ν : Fin n → k) (hν : Function.Injective ν) :
    (Matrix.of fun i j : Fin n => ∑ c, ν c ^ ((i : ℕ) + j)).det ≠ 0 := by sorry
