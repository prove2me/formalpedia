-- Prove2me | Theorems.hex_18.hex_78.Thm_BN_configL_apply
-- name    : BN.configL_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:00:10.114022+00:00
-- url     : https://prove2.me/theorems/1878e921-4ef4-5a95-b9a0-05f0b36969ae
-- title:
--   BN: config L apply
-- statement:
--   The BN construction uses the config L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L257-L266
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L257-L266

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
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

theorem BN.configL_apply (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (α β : ConfigIdx k p) :
    configL s t ρ x α β =
      ∑ i, s i *
          vecMulVec (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i))
            (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i)) α β
        + ∑ i, ∑ j, (s i * ρ j * truncSq (t i) (x j)) *
            vecMulVec (e (idxZ (p := p) i) - e (idxY (k := k) j))
              (e (idxZ (p := p) i) - e (idxY (k := k) j)) α β := by sorry
