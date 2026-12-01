-- Prove2me | solution 1 for KKPSpectral.BN.vecMulVec_sub_single_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:30.976661+00:00
-- url     : https://prove2.me/submissions/c060cb46-c74d-43ec-9335-0687af953180

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
public import Theorems.hex_d3.hex_f5.Thm_KKPSpectral_BN_sub_single_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [DecidableEq n] {i j : n} (hij : i ≠ j)
    (a b : n) :
    vecMulVec (e i - e j) (e i - e j) a b =
      if a = i ∧ b = i then 1
      else if a = j ∧ b = j then 1
      else if a = i ∧ b = j then -1
      else if a = j ∧ b = i then -1
      else 0 := by
  simp only [vecMulVec_apply, sub_single_apply hij]
  split_ifs <;> simp_all
end BN
