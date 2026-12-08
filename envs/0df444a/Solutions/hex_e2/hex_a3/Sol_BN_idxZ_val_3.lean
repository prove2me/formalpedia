-- Prove2me | solution 3 for BN.idxZ_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:59.304766+00:00
-- url     : https://prove2.me/submissions/9f511cea-1675-4363-aadf-bc3481dce598

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
theorem solution (i : Fin k) : (idxZ (p := p) i).val = i.val + 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold val; try unfold i.val; first | rfl | simp_all | ring | omega | grind | aesop)
