-- Prove2me | Theorems.hex_48.hex_10.Thm_RamanujanNested_rollUp_linearCoeff_bounded_general
-- name    : RamanujanNested.rollUp_linearCoeff_bounded_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:55:08.201508+00:00
-- url     : https://prove2.me/theorems/4810ad42-ec25-5cf7-8de5-ce5f7c59ecc6
-- title:
--   Ramanujan Nested: roll Up linear Coeff bounded general
-- statement:
--   **Moving-ceiling boundedness, ALL positive slopes.** Same shift relation
--   as `rollUp_linearCoeff_bounded`, but with ceiling `C(N) = N+1` instead of
--   `C(N) = N`. The key inequality `1 + a_1(N)·C(N+m) ≤ C(N)²` reduces (after
--   expanding) to `0 ≤ N + m + m²`, true for any `m > 0` and `N ≥ 0` — no lower
--   bound on `m` is needed, unlike `rollUp_linearCoeff_bounded`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneral.lean#L42-L76
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneral.lean#L42-L76

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Mathlib
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_linearCoeff_bounded_general :
    ∀ (d : ℕ) (m N T : ℝ), 0 < m → 2 * m ≤ N → 0 ≤ T → T ≤ N + 1 →
      0 ≤ rollUp (linearCoeff m N) T d ∧ rollUp (linearCoeff m N) T d ≤ N + 1 := by sorry
