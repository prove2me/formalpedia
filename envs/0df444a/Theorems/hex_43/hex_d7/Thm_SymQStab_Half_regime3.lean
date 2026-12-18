-- Prove2me | Theorems.hex_43.hex_d7.Thm_SymQStab_Half_regime3
-- name    : SymQStab.Half.regime3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:55.08509+00:00
-- url     : https://prove2.me/theorems/43d71288-c0b9-5242-8ec6-f07bc855bce6
-- title:
--   Regime III: the half-order inequality on 13/25 <= |rho| <= R_*
-- statement:
--   ## Regime III: the moderate-to-high regime $13/25 \le |\rho| \le R_*$ (Section 4.4)
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $13/25 \le |\rho| \le R_*$,
--
--   $0 \le \Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|).$
--
--   The obstacle here is that the symmetric excess cannot distinguish sparse from dense functions, so the concavity gain from averaging two unequal subcubes cannot absorb the curvature loss. The proof breaks the symmetry with an asymmetric kernel and propagates a one-sided inductive bound using tailored degree-14 polynomial profiles on ten contiguous cells; averaging a function with its monotone dual cancels the asymmetry. This regime is proved independently of the others and supplies the continuation anchor $\rho_0 = 27/50$ for Regime II.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.regime3 :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 13 / 25 ≤ |ρ| → |ρ| ≤ R_old → 0 ≤ deficit ρ f := by
  sorry
