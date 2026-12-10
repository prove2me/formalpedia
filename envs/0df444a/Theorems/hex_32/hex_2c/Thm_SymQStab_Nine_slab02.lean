-- Prove2me | Theorems.hex_32.hex_2c.Thm_SymQStab_Nine_slab02
-- name    : SymQStab.Nine.slab02
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:24:51.82014+00:00
-- url     : https://prove2.me/theorems/322c7603-c357-5c60-b891-94db5750ae6e
-- title:
--   Interior slab 02: strict q = 9 stability on [17 / 50, 2 / 5]
-- statement:
--   ## Interior slab 02 of the $q = 9$ cover
--
--   For every $n \ge 0$, every balanced monotone Boolean non-dictator $g : \{-1,1\}^n \to \{-1,1\}$ and every $\rho$ with $17 / 50 \le \rho \le 2 / 5$,
--
--   $\mathbb{E}\!\left[F_9(T_\rho g)\right] < F_9(\rho).$
--
--   This is slab 02 of the $37$-slab interior partition of the manuscript's Section 4.11, the interval $[17 / 50, 2 / 5]$. The manuscript discharges each slab through the elliptic-cone two-point subsolution (Section 4.10) together with the Fourier and Khintchine engines and the spectral and chaos cuts (Section 4.9), all of it inside the Lean 4 formalisation.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.slab02 :
    MonotoneSlabStrict (17 / 50) (2 / 5) := by
  sorry
