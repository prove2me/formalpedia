-- Prove2me | Theorems.hex_05.hex_7f.Thm_Nikodym_LowerBound_tangentIdeal_ne_top
-- name    : Nikodym.LowerBound.tangentIdeal_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:10.34731+00:00
-- url     : https://prove2.me/theorems/057f030f-6c0f-403b-81e2-aa88f958f1c4
-- title:
--   Lower Bound: tangent Ideal ne top
-- statement:
--   Blueprint J01: the tangent-cone ideal of an ideal contained in `𝔪` is proper.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L142-L147
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L142-L147

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}

theorem Nikodym.LowerBound.tangentIdeal_ne_top (hI : I ≤ idealOfVars (Fin d) K) : tangentIdeal I ≠ ⊤ := by sorry
