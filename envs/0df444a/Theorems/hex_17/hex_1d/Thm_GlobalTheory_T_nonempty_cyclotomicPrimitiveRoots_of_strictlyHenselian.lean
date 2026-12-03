-- Prove2me | Theorems.hex_17.hex_1d.Thm_GlobalTheory_T_nonempty_cyclotomicPrimitiveRoots_of_strictlyHenselian
-- name    : GlobalTheory.T.nonempty_cyclotomicPrimitiveRoots_of_strictlyHenselian
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:30:39.705122+00:00
-- url     : https://prove2.me/theorems/171d4f64-8e36-5634-8ad2-b14693020e3b
-- title:
--   T: nonempty cyclotomic Primitive Roots of strictly Henselian
-- statement:
--   The T construction uses the nonempty cyclotomic Primitive Roots of strictly Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyCyclotomicPrimitiveRootsOfStrictlyHenselStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyCyclotomicPrimitiveRootsOfStrictlyHenselStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyCyclotomicPrimitiveRootsOfStrictlyHensel
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_22.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyCyclotomicPrimitiveRootsOfStrictlyHenselStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_cyclotomicPrimitiveRoots_of_strictlyHenselian : ∀ (q : ℕ) (A : Type) [CommRing A], SH A → IsUnit (q : A) → Nonempty (Prim q A) := by sorry
