-- Prove2me | Theorems.hex_21.hex_03.Thm_BN_isCompact_rankOneGenerators
-- name    : BN.isCompact_rankOneGenerators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:20.3771+00:00
-- url     : https://prove2.me/theorems/2103842f-c14f-405f-96bc-d3de9281d6dc
-- title:
--   BN: is Compact rank One Generators
-- statement:
--   CP06: the unit-mass rank-one generators are compact.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L69-L70
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L69-L70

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

theorem BN.isCompact_rankOneGenerators : IsCompact (rankOneGenerators (n := n)) := by sorry
