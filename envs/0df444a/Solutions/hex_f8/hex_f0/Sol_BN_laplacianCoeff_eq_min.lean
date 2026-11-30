-- Prove2me | solution 1 for BN.laplacianCoeff_eq_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:47:29.574223+00:00
-- url     : https://prove2.me/submissions/c6e02c21-ff12-4778-b9ea-f9b921723684

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_94.hex_0f.Thm_BN_ite_neg_sq_eq_min_sq
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) (i j : n) :
    laplacianCoeff X i j = if i < j then (min (X i j) 0) ^ 2 else 0 := by
  unfold laplacianCoeff
  by_cases hij : i < j <;> simp [hij, ite_neg_sq_eq_min_sq]
end BN
