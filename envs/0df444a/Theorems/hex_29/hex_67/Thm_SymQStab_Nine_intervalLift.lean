-- Prove2me | Theorems.hex_29.hex_67.Thm_SymQStab_Nine_intervalLift
-- name    : SymQStab.Nine.intervalLift
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T04:27:03.70152+00:00
-- url     : https://prove2.me/theorems/2967f558-2fde-53ad-ac19-9ed6935706bc
-- title:
--   The [1,9] interval interpolation of symmetric q-stability, for Boolean inputs
-- statement:
--   ## The $[1,9]$ interval interpolation, for Boolean inputs
--
--   **Mechanism lemma** (the formalisation of the $[a,b]$ interval interpolation property used to close the range $q \in [1,9]$). If the $q = 9$ inequality holds for a balanced Boolean function at correlation $\rho$, then the inequality holds for that function at every exponent $q \in [1,9]$.
--
--   The mechanism is the exponential Descartes rule of signs: $\Delta(q) = \mathbb{E}[S_q(T_\rho f)] - S_q(\rho)$ is a finite exponential sum in $q$ with at most four sign changes, so the sign of $\Delta$ on $[1,9]$ is forced by its sign at the endpoints and at the stationary points supplied by Rolle’s theorem. The upstream donor is `YuQ9.Reduction.Descartes.delta_nonpos_Icc_one_nine_of_nine_nonpos`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.intervalLift :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|) := by
  sorry
