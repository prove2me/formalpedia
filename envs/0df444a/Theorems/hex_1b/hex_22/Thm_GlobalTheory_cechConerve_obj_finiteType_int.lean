-- Prove2me | Theorems.hex_1b.hex_22.Thm_GlobalTheory_cechConerve_obj_finiteType_int
-- name    : GlobalTheory.cechConerve_obj_finiteType_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:24:43.888873+00:00
-- url     : https://prove2.me/theorems/1b221f16-41c9-5215-80e8-a4096d1d6fc2
-- title:
--   Global Theory: cech Conerve obj finite Type int
-- statement:
--   The Global Theory construction uses the cech Conerve obj finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveObjFiniteTypeInt.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveObjFiniteTypeInt.lean#L56-L59

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveObjFiniteTypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC

theorem GlobalTheory.cechConerve_obj_finiteType_int : ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), Algebra.FiniteType ℤ B →
    ∀ k : SimplexCategory, Algebra.FiniteType ℤ ((Arrow.mk g).cechConerve.obj k) := by sorry
