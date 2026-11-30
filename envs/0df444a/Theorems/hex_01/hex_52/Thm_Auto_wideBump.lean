-- Prove2me | Theorems.hex_01.hex_52.Thm_Auto_wideBump
-- name    : Auto.wideBump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:45:00.570322+00:00
-- url     : https://prove2.me/theorems/015248db-a3bf-503f-a456-dc89a1f0f0a3
-- title:
--   Auto: wide Bump
-- statement:
--   **Lemma.**
--
--   Let $k \leq 2$, $t\in [2^{1-k}, 2^{2-k}]$. Then for every $u\in \mathbb{R}$ and $N\ge 0$,
--
--   $$
--   \langle u-t\rangle^{N} \le C_{\text{lem:widebump},N} 2^{-kN}\langle u\rangle^{N},
--   $$
--
--   where $C_{\text{lem:widebump},N}=2^{3N}$.
--
--   See also `Auto.wideBump`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L215-L278
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L215-L278

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.wideBump (k : ℤ) (hk : k ≤ 2) (t : ℝ)
    (ht : t ∈ Set.Icc ((2 : ℝ) ^ (1 - k)) ((2 : ℝ) ^ (2 - k)))
    (u N : ℝ) (hN : 0 ≤ N) :
    Real.rpow (bracketBump (u - t)) N ≤
      C_wideBump N * Real.rpow 2 (-((k : ℝ) * N)) *
        Real.rpow (bracketBump u) N := by sorry
