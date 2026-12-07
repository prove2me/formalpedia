-- Prove2me | solution 2 for BN.mem_l2Sphere
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:59.884486+00:00
-- url     : https://prove2.me/submissions/36442170-0bc2-4622-9b37-be75118c54d6

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
theorem solution {x : n → ℝ} : x ∈ l2Sphere ↔ ∑ i, x i ^ 2 = 1 := by 
  exact Iff.rfl
