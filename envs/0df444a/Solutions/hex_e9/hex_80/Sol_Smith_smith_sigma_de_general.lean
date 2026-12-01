-- Prove2me | solution 1 for Smith.smith_sigma_de_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:45.339386+00:00
-- url     : https://prove2.me/submissions/2a45f54b-97a5-4098-9532-bfbf58566197

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_4a.hex_2d.Thm_Smith_smithF_determinant

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) :
    (smithF N (fun n => (∑ d ∈ Nat.divisors n, d : ℤ))).det
      = ∏ i : Fin N, ((i : ℕ) + 1 : ℤ) := by
  apply smithF_determinant
  intro m hm
  apply Finset.sum_congr rfl
  intro d hd; rfl
end Smith
