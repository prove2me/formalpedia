-- Prove2me | solution 1 for KKPSpectral.BN.posPart_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:47:32.954918+00:00
-- url     : https://prove2.me/submissions/7d23ea33-fd51-4282-9bce-3fa69448b4b2

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution (X : Matrix m n ℝ) (i : m) (j : n) :
    posPart X i j = max (X i j) 0 :=
  rfl
end BN
