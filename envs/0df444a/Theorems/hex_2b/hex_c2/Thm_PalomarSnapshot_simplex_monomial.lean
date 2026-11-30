-- Prove2me | Theorems.hex_2b.hex_c2.Thm_PalomarSnapshot_simplex_monomial
-- name    : PalomarSnapshot.simplex_monomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:37:06.729138+00:00
-- url     : https://prove2.me/theorems/2bc2df11-16f7-5118-8bd1-5c82ca2836d4
-- title:
--   Palomar Snapshot: simplex monomial
-- statement:
--   Simplex monomial integral with coordinate-volume normalization, including the singleton case.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L99-L102
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L99-L102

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

theorem PalomarSnapshot.simplex_monomial [Nonempty ι] (m : ι → ℕ) :
    ∫ u in simplex, (∏ i, u i ^ m i) ∂simplexMeasure =
      (∏ i, Nat.factorial (m i)) / (Nat.factorial (Fintype.card ι + (∑ i, m i) - 1) : ℝ) := by sorry
