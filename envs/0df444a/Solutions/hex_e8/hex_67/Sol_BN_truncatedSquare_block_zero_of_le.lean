-- Prove2me | solution 1 for BN.truncatedSquare_block_zero_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:30.562351+00:00
-- url     : https://prove2.me/submissions/f6194808-ee0b-419d-9f93-61f745df96a2

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_ee.hex_91.Thm_BN_truncatedSquare_eq_zero_of_le

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {k : ℕ} {a t : Fin k → ℝ}
    (ha : Monotone a) (ht : Monotone t) {s j0 i j : Fin k}
    (hj0 : t j0 ≤ a s) (hi : s ≤ i) (hj : j ≤ j0) :
    truncatedSquare a t i j = 0 := by
  have : t j ≤ a i := (ht hj).trans (hj0.trans (ha hi))
  simpa [truncatedSquare_apply] using truncatedSquare_eq_zero_of_le this
end BN
