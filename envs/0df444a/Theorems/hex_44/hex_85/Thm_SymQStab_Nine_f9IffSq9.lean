-- Prove2me | Theorems.hex_44.hex_85.Thm_SymQStab_Nine_f9IffSq9
-- name    : SymQStab.Nine.f9IffSq9
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:31:27.315226+00:00
-- url     : https://prove2.me/theorems/44850be6-4b43-55b8-bdf3-f68bcca0ad49
-- title:
--   Equivalence of the two q = 9 potentials at the level of the inequality
-- statement:
--   ## The two $q = 9$ potentials are interchangeable at the level of the inequality
--
--   **Mechanism lemma.** For every $f$ and $\rho$, the polynomial form of the $q = 9$ inequality and the exponential form of the same inequality are equivalent:
--
--   $$\mathbb{E}[F_9(T_\rho f)] \le F_9(|\rho|) \quad\Longleftrightarrow\quad \mathbb{E}[S_9(T_\rho f)] \le S_9(|\rho|).$$
--
--   This is the pointwise identity $F_9(t) = 256\,S_9(t) - 1$ pushed through the uniform average. It is what allows the $q = 9$ statements (written with $F_9$) and the $q \in [1,9]$ statements (written with $S_q$) to be composed. The upstream donor is `YuQ9.SpecSanity.two_five_six_mul_Sq_nine_sub_one` together with the linearity of `expect`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.f9IffSq9 :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      (expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) ↔
      (expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 |ρ|) := by
  sorry
