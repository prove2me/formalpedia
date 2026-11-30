-- Prove2me | Theorems.hex_19.hex_0d.Thm_PalomarSnapshot_l_native
-- name    : PalomarSnapshot.l_native
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:45:44.141313+00:00
-- url     : https://prove2.me/theorems/190dd808-45d3-543b-810c-4b72a6d002b2
-- title:
--   Palomar Snapshot: l native
-- statement:
--   L equals the native power-logarithm average on the hull-admissible slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L192-L195
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L192-L195

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]

theorem PalomarSnapshot.l_native (t : ℂ) {b z : ι → ℂ} (hb : ∀ i, 0 < (b i).re)
    (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regL t b z = average b z (fun w => w ^ t * log w) := by sorry
