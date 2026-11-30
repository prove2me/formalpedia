-- Prove2me | solution 1 for BN.posSemidef_hadamard_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:14:30.305431+00:00
-- url     : https://prove2.me/submissions/69a2c6ff-77e7-476d-bf39-6aaea743e8f5

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_45.hex_a3.Thm_BN_posSemidef_hadamard

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) : (X ⊙ X).PosSemidef :=
  posSemidef_hadamard hX hX
end BN
