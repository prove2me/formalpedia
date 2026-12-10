-- Prove2me | Theorems.hex_2c.hex_01.Thm_SymQStab_Nine_intervalLiftStrict
-- name    : SymQStab.Nine.intervalLiftStrict
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T04:30:42.266772+00:00
-- url     : https://prove2.me/theorems/2c01041c-e76d-572e-a661-e78b1647b0a1
-- title:
--   The strict [1,9] interval interpolation of symmetric q-stability, for Boolean inputs
-- statement:
--   ## The $[1,9]$ interval interpolation, strict version, for Boolean inputs
--
--   **Mechanism lemma.** If the strict $q = 9$ inequality holds for a balanced Boolean non-dictator at an interior correlation $0 < |\rho| < 1$, then it holds strictly for the same function at every exponent $q \in (1,9]$.
--
--   The mechanism is the exponential Descartes rule of signs applied to $\Delta(q) = \mathbb{E}[S_q(T_\rho f)] - S_q(\rho)$: it is a finite exponential sum in $q$ with at most four sign changes, so the strict sign at $q = 9$ forces the strict sign throughout $(1,9]$. The upstream donor is `YuQ9.Reduction.Descartes.delta_neg_Ioc_one_nine_of_nine_neg`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.intervalLiftStrict :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) := by
  sorry
