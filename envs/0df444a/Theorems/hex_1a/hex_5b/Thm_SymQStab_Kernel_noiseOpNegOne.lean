-- Prove2me | Theorems.hex_1a.hex_5b.Thm_SymQStab_Kernel_noiseOpNegOne
-- name    : SymQStab.Kernel.noiseOpNegOne
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:26:24.549097+00:00
-- url     : https://prove2.me/theorems/1a5b2258-d0d5-512d-94d2-3b7387c583ad
-- title:
--   The noise operator at rho = -1 is the antipodal pullback
-- statement:
--   ## The noise operator at rho = -1 is the antipodal pullback
--
--   T_{-1} f at x equals f evaluated at the antipode of x on the cube.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.noiseOpNegOne :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool),
      noiseOp (N := N) (-1) f x = f (fun i => !(x i))) := by
  sorry
