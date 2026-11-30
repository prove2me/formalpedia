-- Prove2me | solution 1 for Polynomial.eval_comp_X_sub_C_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:53:12.652847+00:00
-- url     : https://prove2.me/submissions/b6ee3c31-8aed-45a3-a841-2ae019544837

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Theorems.hex_13.hex_f5.Thm_Polynomial_eval_comp_X_sub_C

set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]
namespace Polynomial
theorem _root_.solution (p : R[X]) {t e : ℕ} (h : e ≤ t) :
    (p.comp (X - C (e : R))).eval (t : R) = p.eval ((t - e : ℕ) : R) := by
  rw [eval_comp_X_sub_C, Nat.cast_sub h]
end Polynomial
