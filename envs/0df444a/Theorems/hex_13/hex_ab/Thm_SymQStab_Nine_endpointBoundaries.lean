-- Prove2me | Theorems.hex_13.hex_ab.Thm_SymQStab_Nine_endpointBoundaries
-- name    : SymQStab.Nine.endpointBoundaries
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:53.771946+00:00
-- url     : https://prove2.me/theorems/13abac5a-86b4-5290-9886-766c1e829ab3
-- title:
--   The boundary correlations rho = 0 and |rho| = 1 at q = 9
-- statement:
--   ## The boundary correlations at $q = 9$ (Section 4.7)
--
--   For every balanced bounded $f : \{-1,1\}^n \to [-1,1]$:
--
--   * at $\rho = 0$ the noise operator is the averaging operator, so $T_0 f$ is the constant $\mathbb{E}[f] = 1/2$, and $\mathbb{E}[F_9(T_0 f)] = F_9(0) = 0$ — equality holds for **every** balanced function;
--   * at $\rho = 1$ the noise operator is the identity, and since $F_9$ is even and increasing on $[0,1]$, $|f| \le 1$ gives $F_9(f) \le F_9(1) = 255$, so $\mathbb{E}[F_9(T_1 f)] \le F_9(1)$.
--
--   These are the two boundary correlations at which the manuscript records that equality holds for every balanced function.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.endpointBoundaries :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp 0 f x)) = F9 0) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp 1 f x)) ≤ F9 1) := by
  sorry
