-- Prove2me | solution 1 for BN.continuous_dotProduct_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:36.507157+00:00
-- url     : https://prove2.me/submissions/fc069171-fb5e-488c-9ef9-56bba0d9d757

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
theorem _root_.solution :
    Continuous fun x : n → ℝ => x ⬝ᵥ B *ᵥ x :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
end BN
