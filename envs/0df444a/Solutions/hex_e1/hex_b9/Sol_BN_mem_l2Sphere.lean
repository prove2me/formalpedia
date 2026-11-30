-- Prove2me | solution 1 for BN.mem_l2Sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:21.451117+00:00
-- url     : https://prove2.me/submissions/f009a14a-ed58-43ad-80d2-733069224dd8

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
namespace BN
theorem _root_.solution {x : n → ℝ} : x ∈ l2Sphere ↔ ∑ i, x i ^ 2 = 1 := Iff.rfl
end BN
