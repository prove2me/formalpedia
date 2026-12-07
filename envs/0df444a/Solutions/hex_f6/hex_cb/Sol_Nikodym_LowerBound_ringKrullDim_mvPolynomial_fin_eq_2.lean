-- Prove2me | solution 2 for Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:07.20864+00:00
-- url     : https://prove2.me/submissions/eb14b835-7d96-4f76-bf15-eda203389338

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K]
theorem solution (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) K) = s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
