-- Prove2me | Theorems.hex_2c.hex_9e.Thm_GlobalTheory_ClassFin_exists_algHom_algebraicClosure_ker_le
-- name    : GlobalTheory.ClassFin.exists_algHom_algebraicClosure_ker_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:16:05.608833+00:00
-- url     : https://prove2.me/theorems/2c9ec5ac-7fd9-41ba-8eee-68a05070192d
-- title:
--   Class Fin: exists alg Hom algebraic Closure ker le
-- statement:
--   The Class Fin construction uses the exists alg Hom algebraic Closure ker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRangeAlgebraMapOfIsNilpotentTmulSub.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRangeAlgebraMapOfIsNilpotentTmulSub.lean#L8-L17

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_e8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeAlgebraMapOfIsNilpotentTmulSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_algHom_algebraicClosure_ker_le (K A : Type) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    ∃ φ : A →ₐ[K] AlgebraicClosure K, ∀ x, φ x = 0 → x ∈ m := by sorry
