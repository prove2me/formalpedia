-- Prove2me | Theorems.hex_05.hex_2e.Thm_PalomarSnapshot_r_joint
-- name    : PalomarSnapshot.r_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:27.036214+00:00
-- url     : https://prove2.me/theorems/052e6368-d502-5ff1-a8bd-c77d771128e6
-- title:
--   Palomar Snapshot: r joint
-- statement:
--   Carlson 6.8-2: joint holomorphy in all exponents, all Dirichlet parameters, and slit-plane nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L147-L151
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L147-L151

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

theorem PalomarSnapshot.r_joint :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      regR (p none) (fun i => p (some (.inl i))) (fun i => p (some (.inr i))))
      {p | ∀ i, p (some (.inr i)) ∈ slitPlane} := by sorry
