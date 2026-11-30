-- Prove2me | solution 1 for BN.idxZ0_ne_idxZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:28.503749+00:00
-- url     : https://prove2.me/submissions/ed36414b-95dd-400c-ad9e-b9e69bb1b965

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_cb.hex_69.Thm_BN_idxZ0_lt_idxZ

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (i : Fin k) : (idxZ0 : ConfigIdx k p) ≠ idxZ i :=
  (idxZ0_lt_idxZ i).ne
end BN
