-- Prove2me | Theorems.hex_38.hex_d8.Thm_BN_idxZ_inj
-- name    : BN.idxZ_inj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:53:54.625136+00:00
-- url     : https://prove2.me/theorems/38d8ea26-8266-4bfb-b2f5-e9e4dcbbd388
-- title:
--   BN: idx Z inj
-- statement:
--   `idxZ` is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L343-L347
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L343-L347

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

theorem BN.idxZ_inj {i h : Fin k} : idxZ (p := p) i = idxZ h ↔ i = h := by sorry
