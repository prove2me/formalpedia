-- Prove2me | Theorems.hex_34.hex_da.Thm_SymQStab_Nine_signReflection
-- name    : SymQStab.Nine.signReflection
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:54.75303+00:00
-- url     : https://prove2.me/theorems/34da6279-cab0-506e-877c-83052fe7ed5c
-- title:
--   Antipodal sign reflection for the q = 9 potential
-- statement:
--   ## Antipodal sign reflection at $q = 9$ (Section 4.7)
--
--   If the symmetric $9$-stability inequality holds at correlation $\rho$ for every balanced bounded function, it holds at correlation $-\rho$ as well. The mechanism is the same as at $q = 1/2$: $F_9$ is even and the antipodal map on the cube is measure preserving.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.signReflection :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp (-ρ) f x)) ≤ F9 |ρ|) := by
  sorry
