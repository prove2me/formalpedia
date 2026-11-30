-- Prove2me | Theorems.hex_33.hex_85.Thm_PalomarSnapshot_gamma_shift
-- name    : PalomarSnapshot.gamma_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:33:09.38916+00:00
-- url     : https://prove2.me/theorems/3385e270-89fc-5158-a9ed-e8f9dc145999
-- title:
--   Palomar Snapshot: gamma shift
-- statement:
--   Reciprocal Gamma shift, including its zeros at nonpositive integers.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L61-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L61-L63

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

theorem PalomarSnapshot.gamma_shift (z : ℂ) (n : ℕ) :
    (Gamma z)⁻¹ = (ascPochhammer ℂ n).eval z * (Gamma (z + n))⁻¹ := by sorry
