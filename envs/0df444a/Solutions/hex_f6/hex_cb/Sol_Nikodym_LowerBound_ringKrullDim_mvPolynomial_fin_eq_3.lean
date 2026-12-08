-- Prove2me | solution 3 for Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:53.451477+00:00
-- url     : https://prove2.me/submissions/86d2f691-49c6-43e2-9b6e-a7140dc4a141

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K]
theorem solution (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) K) = s := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ringKrullDim; try unfold MvPolynomial; first | rfl | omega | ring | norm_num | simp_all | grind)
