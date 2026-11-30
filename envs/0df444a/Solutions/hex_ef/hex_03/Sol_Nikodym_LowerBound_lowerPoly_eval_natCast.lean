-- Prove2me | solution 1 for Nikodym.LowerBound.lowerPoly_eval_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:55:03.685244+00:00
-- url     : https://prove2.me/submissions/9b82cd69-0f7d-412f-86d8-4c905050dcc3

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_d8.hex_4d.Thm_Nikodym_LowerBound_choosePoly_eval_natCast
import Theorems.hex_cd.hex_e8.Thm_Polynomial_eval_comp_X_sub_C_natCast


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (k : ℕ) {Δ : ℕ} (e : Fin Δ → ℕ) {t : ℕ} (ht : ∀ i, e i ≤ t) :
    (lowerPoly k e).eval (t : ℚ) = ((∑ i, (t - e i + k).choose k : ℕ) : ℚ) := by
  rw [lowerPoly, eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_comp_X_sub_C_natCast _ (ht i), choosePoly_eval_natCast]
end Nikodym.LowerBound
