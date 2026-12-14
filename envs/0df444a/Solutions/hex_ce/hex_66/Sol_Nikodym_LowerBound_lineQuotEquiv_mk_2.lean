-- Prove2me | solution 2 for Nikodym.LowerBound.lineQuotEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:10.712001+00:00
-- url     : https://prove2.me/submissions/f162c5b0-c708-48fa-b0ad-0722163dd3fe

import Mathlib
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}
theorem solution (b : Fin d → K) (hv : v ≠ 0) (f : MvPolynomial (Fin d) K) :
    lineQuotEquiv b hv (Ideal.Quotient.mk (lineIdeal b v) f) = lineRes b v f := by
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
  | (try unfold lineQuotEquiv; try unfold Ideal.Quotient.mk; try unfold lineIdeal; first | rfl | omega | ring | norm_num | simp_all | grind)
