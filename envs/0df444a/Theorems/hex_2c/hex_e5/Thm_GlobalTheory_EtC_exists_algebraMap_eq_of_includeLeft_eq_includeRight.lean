-- Prove2me | Theorems.hex_2c.hex_e5.Thm_GlobalTheory_EtC_exists_algebraMap_eq_of_includeLeft_eq_includeRight
-- name    : GlobalTheory.EtC.exists_algebraMap_eq_of_includeLeft_eq_includeRight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T19:36:12.009144+00:00
-- url     : https://prove2.me/theorems/2ce54f19-b9ff-56ee-88ea-5804f82ebd1a
-- title:
--   Et C: exists algebra Map eq of include Left eq include Right
-- statement:
--   The Et C construction uses the exists algebra Map eq of include Left eq include Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqI.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqI.lean#L8-L19

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Definitions.hex_a8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.exists_algebraMap_eq_of_includeLeft_eq_includeRight :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] (b : B),
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) b =
        (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) b →
      ∃ a : A, algebraMap A B a = b := by sorry
