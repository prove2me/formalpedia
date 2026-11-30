-- Prove2me | solution 1 for BN.idxY_ne_idxZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:57:03.861847+00:00
-- url     : https://prove2.me/submissions/7c50042c-5c34-46cb-a5b7-a053fa8093b4

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_5e.hex_3a.Thm_BN_idxZ_ne_idxY


set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
namespace BN
theorem _root_.solution (i : Fin k) (j : Fin p) :
    (idxY (k := k) j : ConfigIdx k p) ≠ idxZ i :=
  (idxZ_ne_idxY (p := p) i j).symm
end BN
