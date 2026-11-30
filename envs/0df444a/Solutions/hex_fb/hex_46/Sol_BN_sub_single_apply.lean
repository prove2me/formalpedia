-- Prove2me | solution 1 for BN.sub_single_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:30:57.937525+00:00
-- url     : https://prove2.me/submissions/6f4a22b5-a5b8-4b29-b923-8302907bda5e

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [DecidableEq n] {i j : n} (hij : i ≠ j) (a : n) :
    (e i - e j) a = if a = i then (1 : ℝ) else if a = j then -1 else 0 := by
  simp only [e, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp_all
end BN
