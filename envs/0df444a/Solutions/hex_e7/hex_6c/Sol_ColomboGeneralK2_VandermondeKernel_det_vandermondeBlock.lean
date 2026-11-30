-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.det_vandermondeBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:42.291797+00:00
-- url     : https://prove2.me/submissions/da8fc4e5-2977-4478-a7f6-08ae122435a8

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_72.hex_8e.Thm_ColomboGeneralK2_VandermondeKernel_det_powerMatrix_lowBlock

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (x : Fin (2 * m) → K) :
    (vandermondeBlock m x).det = vandermondeProduct m x :=
  det_powerMatrix_lowBlock m x
end ColomboGeneralK2.VandermondeKernel
