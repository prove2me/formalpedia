-- Prove2me | solution 1 for BN.sum_sum_ite_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:31:21.959881+00:00
-- url     : https://prove2.me/submissions/82dee57e-7542-4067-9ec1-ed774ddf7958

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [LinearOrder n]
namespace BN
theorem _root_.solution (f : n → n → ℝ) (i j : n) :
    ∑ p, ∑ q, (if p = i ∧ q = j then f p q else 0) = f i j := by
  simp [ite_and, sum_ite_eq']
end BN
