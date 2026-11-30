-- Prove2me | Theorems.hex_10.hex_e5.Thm_BN_isCompact_nonnegativeUnitSphere
-- name    : BN.isCompact_nonnegativeUnitSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:38.889648+00:00
-- url     : https://prove2.me/theorems/10e526c8-0c1d-5c3e-9838-48c76bcb962d
-- title:
--   BN: is Compact nonnegative Unit Sphere
-- statement:
--   The BN construction uses the is Compact nonnegative Unit Sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L58-L66
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L58-L66

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.isCompact_nonnegativeUnitSphere : IsCompact (nonnegativeUnitSphere (n := n)) := by sorry
