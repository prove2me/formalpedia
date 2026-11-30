-- Prove2me | solution 1 for BN.M_mulVec_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:19:25.857954+00:00
-- url     : https://prove2.me/submissions/a1ddfb0a-3144-42b6-9ff1-421981148879

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_31.hex_43.Thm_BN_vecMulVec_sub_single_mulVec_one
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) :
    M X *ᵥ (1 : n → ℝ) = (X ⊙ X) *ᵥ (1 : n → ℝ) := by
  simp only [M, add_mulVec, sum_mulVec, smul_mulVec]
  refine add_eq_left.mpr ?_
  refine Fintype.sum_eq_zero _ fun i ↦ Fintype.sum_eq_zero _ fun j ↦ ?_
  rw [vecMulVec_sub_single_mulVec_one, smul_zero]
end BN
