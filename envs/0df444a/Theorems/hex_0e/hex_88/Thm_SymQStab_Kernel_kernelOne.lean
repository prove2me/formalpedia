-- Prove2me | Theorems.hex_0e.hex_88.Thm_SymQStab_Kernel_kernelOne
-- name    : SymQStab.Kernel.kernelOne
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:53.821297+00:00
-- url     : https://prove2.me/theorems/0e88328e-a9e6-502d-8d01-cb4ab66b4fb0
-- title:
--   The Bonami-Beckner kernel at rho = 1 is the point mass
-- statement:
--   ## The noise kernel at rho = 1
--
--   At the maximal correlation the Bonami-Beckner kernel degenerates to the point mass: it is 1 if x = y and 0 otherwise. Equivalently T_1 is the identity operator.
--
--   This is the first of the global reductions of Section 4.1 and it is what makes the endpoint correlation |rho| = 1 elementary.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.kernelOne :
    (∀ (N : ℕ) (x y : Fin N → Bool),
      noiseKernel (N := N) 1 x y = if x = y then 1 else 0) := by
  sorry
