-- Prove2me | solution 1 for BN.sub_single_dotProduct_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:46.323131+00:00
-- url     : https://prove2.me/submissions/ca19bc60-1412-4189-ad90-5d8e295d70f7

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
theorem _root_.solution (i j : n) :
    (e i - e j) ⬝ᵥ (1 : n → ℝ) = 0 := by
  simp [e, Pi.sub_apply, dotProduct, Pi.single_apply]
end BN
