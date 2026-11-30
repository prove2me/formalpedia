-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:02:15.583589+00:00
-- url     : https://prove2.me/submissions/055cb842-fd21-437d-8044-8b99223123d1

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K]
namespace Nikodym.LowerBound
theorem _root_.solution (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) K) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp
end Nikodym.LowerBound
