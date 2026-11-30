-- Prove2me | solution 1 for D1Bound5.finiteA_choose_five
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:36:41.250379+00:00
-- url     : https://prove2.me/submissions/0d284453-5f1b-4db1-a435-af0265946933

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_8b.hex_9a.Thm_D1Bound5_finiteA_choose_four

section
namespace D1Bound5
variable {F : Type*} [Field F] [CharZero F]







theorem _root_.solution (r : F) : Ring.choose r 5 = r*(r-1)*(r-2)*(r-3)*(r-4)/120 := by
  have h := Ring.choose_smul_choose (r := r) (n := 5) (k := 1) (by decide)
  norm_num [nsmul_eq_mul,Ring.choose_one_right,finiteA_choose_four] at h
  apply (eq_div_iff (by norm_num : (120 : F) ≠ 0)).mpr
  linear_combination 24*h

end D1Bound5
end
