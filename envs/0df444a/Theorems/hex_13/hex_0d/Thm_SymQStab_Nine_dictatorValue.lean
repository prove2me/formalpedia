-- Prove2me | Theorems.hex_13.hex_0d.Thm_SymQStab_Nine_dictatorValue
-- name    : SymQStab.Nine.dictatorValue
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:46:18.438372+00:00
-- url     : https://prove2.me/theorems/130d4471-64b6-5e21-88ec-bf8f1a6816a1
-- title:
--   A dictator attains the q = 9 potential value F9(|rho|)
-- statement:
--   ## A dictator attains the $q = 9$ potential value
--
--   **Mechanism lemma.** For every function $f$ that is a dictator, and every $\rho \in \mathbb{R}$,
--
--   $$\mathbb{E}\!\left[F_9(T_\rho f)\right] = F_9(|\rho|).$$
--
--   This is the sharp end of the $q = 9$ inequality: the dictator and the anti-dictator attain the bound. It is needed twice: once to close the case in which the monotone rearrangement of the previous lemma happens to be a dictator, and once to certify that the equality case of the $q = 9$ inequality is exactly the dictators.
--
--   The upstream donor is `YuQ9.Bridge.expect_noiseOp_dictator` (`YuQ9/Bridge/Defs.lean:163`), the general statement that every even potential $\Psi$ takes the value $\Psi(|\rho|)$ at a dictator; $F_9$ is even because it is a polynomial in $t^2$.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.dictatorValue :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsDictator f →
      expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ|) := by
  sorry
