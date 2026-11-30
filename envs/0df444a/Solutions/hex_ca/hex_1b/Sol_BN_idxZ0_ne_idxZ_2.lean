-- Prove2me | solution 2 for BN.idxZ0_ne_idxZ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:49:32.030982+00:00
-- url     : https://prove2.me/submissions/3c1c96a5-e314-4f2b-a0b8-04eabc2258fa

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

theorem solution (i : Fin k) : (idxZ0 : ConfigIdx k p) ≠ idxZ i := by
  intro h
  have := congrArg (configIdxEquiv k p) h
  simp [idxZ0, idxZ] at this

