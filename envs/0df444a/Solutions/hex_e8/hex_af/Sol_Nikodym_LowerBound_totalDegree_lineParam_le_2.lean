-- Prove2me | solution 2 for Nikodym.LowerBound.totalDegree_lineParam_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:23:36.052269+00:00
-- url     : https://prove2.me/submissions/8cd1e6e5-20bb-4521-9b77-c2d4ae0d01d0

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem solution (i : Fin d) : (lineParam b v i).totalDegree ≤ 1 := by
  unfold lineParam
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  simp only [max_le_iff, zero_le, and_true]
  rw [MvPolynomial.totalDegree_X]

