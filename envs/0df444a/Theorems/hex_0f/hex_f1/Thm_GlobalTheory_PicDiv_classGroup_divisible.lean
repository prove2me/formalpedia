-- Prove2me | Theorems.hex_0f.hex_f1.Thm_GlobalTheory_PicDiv_classGroup_divisible
-- name    : GlobalTheory.PicDiv.classGroup_divisible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:04:07.083375+00:00
-- url     : https://prove2.me/theorems/0ff1178e-4782-5f57-b300-1cc1c3bf0122
-- title:
--   Pic Div: class Group divisible
-- statement:
--   The Pic Div construction uses the class Group divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupDedekindAlgClosedDivisible.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupDedekindAlgClosedDivisible.lean#L7-L14

import Mathlib
import Definitions.hex_92.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosedStatement
import Definitions.hex_c5.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupDedekindAlgClosedDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv

theorem GlobalTheory.PicDiv.classGroup_divisible : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), (q : k) ≠ 0 →
    ∀ c : ClassGroup B, ∃ d : ClassGroup B, d ^ q = c := by sorry
