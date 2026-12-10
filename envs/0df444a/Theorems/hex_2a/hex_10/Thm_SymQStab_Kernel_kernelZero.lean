-- Prove2me | Theorems.hex_2a.hex_10.Thm_SymQStab_Kernel_kernelZero
-- name    : SymQStab.Kernel.kernelZero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:55.269777+00:00
-- url     : https://prove2.me/theorems/2a108ff7-272d-5d6e-96d2-c8419091770e
-- title:
--   The Bonami-Beckner kernel at rho = 0 is the uniform measure
-- statement:
--   ## The noise kernel at rho = 0
--
--   At zero correlation the kernel is the uniform measure on the cube, independent of its argument: it equals 2^{-N} for every pair x, y. Equivalently T_0 is the averaging operator, so for a balanced function T_0 f = 0 identically.
--
--   This is the reason the manuscript records equality at the boundary correlation rho = 0 for every balanced function.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.kernelZero :
    (∀ (N : ℕ) (x y : Fin N → Bool),
      noiseKernel (N := N) 0 x y = (1 / 2 : ℝ) ^ N) := by
  sorry
