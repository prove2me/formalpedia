-- Prove2me | solution 1 for BN.CP.Pair.weightedLaplacian_apply_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:58:05.679242+00:00
-- url     : https://prove2.me/submissions/a1d28d87-f755-4849-b6ba-2d50ba4bcc00

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_9d.hex_a6.Thm_BN_CP_Pair_vecMulVec_sub_single_offDiag
import Theorems.hex_ac.hex_08.Thm_BN_CP_Pair_mem_offDiagLt
import Theorems.hex_7a.hex_a9.Thm_BN_CP_Pair_eq_of_lt_pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_46.hex_28.Thm_BN_vecMulVec_sub_single_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]
namespace BN
theorem _root_.solution (ℓ : n → n → ℝ) {i j : n} (hij : i < j) :
    weightedLaplacian ℓ i j = -ℓ i j := by
  simp only [weightedLaplacian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have himem : (i, j) ∈ offDiagLt := mem_offDiagLt.2 hij
  refine (Finset.sum_eq_single (i, j) ?_ ?_).trans ?_
  · intro p hp hne
    have hpq : p.1 ≠ p.2 :=
      (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hpair : ({p.1, p.2} : Set n) ≠ {i, j} := by
      intro h
      exact hne (Prod.ext_iff.mpr (eq_of_lt_pair hplt hij h))
    simp [vecMulVec_sub_single_offDiag hpq hij.ne hpair]
  · intro h
    exact (h himem).elim
  · rw [vecMulVec_sub_single_apply hij.ne]
    simp [hij.ne, hij.ne.symm]
end BN
