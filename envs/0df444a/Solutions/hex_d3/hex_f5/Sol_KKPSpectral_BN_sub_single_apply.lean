-- Prove2me | solution 1 for KKPSpectral.BN.sub_single_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:48:08.707352+00:00
-- url     : https://prove2.me/submissions/202e1564-6925-4ed0-a901-358d49aca0b6

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
@[expose] public section
public section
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
