-- Prove2me | Theorems.hex_0b.hex_4c.Thm_BN_det_elimGramZY_factor
-- name    : BN.det_elimGramZY_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:41:49.847953+00:00
-- url     : https://prove2.me/theorems/0b4c96a8-c5b7-5d36-8326-6dd0b23e05e5
-- title:
--   BN: det elim Gram ZY factor
-- statement:
--   EL06: a `y`-row Gram/coupling block factors `ρ` from the last row and
--   `s` from every `z`-row/column.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L736-L755
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L736-L755

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.det_elimGramZY_factor (s t : Fin k → ℝ) (ρval xval : ℝ) {m : ℕ}
    (e : Fin m → Fin k) (jidx : Fin k) :
    (elimGramZY s t ρval xval e jidx).det =
      (∏ a, if a = Fin.last m then ρval else s (elimSnoc e jidx a)) *
        (∏ b, s (elimSnoc e jidx b)) *
          (elimKernelMinorZY t xval e jidx).det := by sorry
