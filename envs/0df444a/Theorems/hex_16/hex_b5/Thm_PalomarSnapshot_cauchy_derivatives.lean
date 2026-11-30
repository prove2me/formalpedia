-- Prove2me | Theorems.hex_16.hex_b5.Thm_PalomarSnapshot_cauchy_derivatives
-- name    : PalomarSnapshot.cauchy_derivatives
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:24.268595+00:00
-- url     : https://prove2.me/theorems/16b577c2-d50b-567e-b41a-7fa1c9abe6e0
-- title:
--   Palomar Snapshot: cauchy derivatives
-- statement:
--   Cauchy's formula for every derivative at any interior point, requiring only boundary continuity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L87-L91
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L87-L91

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

theorem PalomarSnapshot.cauchy_derivatives {c : ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hr : 0 < r) (n : ℕ) {w : ℂ} (hw : w ∈ Metric.ball c r) :
    iteratedDeriv n f w = (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ s in C(c, r), (s - w) ^ (-(n + 1 : ℤ)) * f s := by sorry
