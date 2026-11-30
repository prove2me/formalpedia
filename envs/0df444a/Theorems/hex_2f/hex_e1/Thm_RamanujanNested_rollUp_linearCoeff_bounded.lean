-- Prove2me | Theorems.hex_2f.hex_e1.Thm_RamanujanNested_rollUp_linearCoeff_bounded
-- name    : RamanujanNested.rollUp_linearCoeff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:47.040051+00:00
-- url     : https://prove2.me/theorems/2fe182b6-efb8-524b-a73c-b16a66f882f7
-- title:
--   Ramanujan Nested: roll Up linear Coeff bounded
-- statement:
--   **Moving-ceiling boundedness, general slope.** Same structure as
--   `rollUp_classicalCoeff_bounded`, but the ceiling now shifts by `m` per layer
--   instead of by a fixed `1`: peeling one layer trades ceiling `N` for `N+m` on
--   a family with parameter shifted the same way. The key algebraic fact that
--   replaces `UnboundedChain.lean`'s exact identity `(N-1)(N+1)+1 = N²` is the
--   *inequality* `(N-m)(N+m)+1 ≤ N²`, i.e. `1 ≤ m²` — which is why `m ≥ 1` is
--   required (and where the argument would break for `0 < m < 1`).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L64-L98
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L64-L98

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_linearCoeff_bounded :
    ∀ (d : ℕ) (m N T : ℝ), 1 ≤ m → 2 * m ≤ N → 0 ≤ T → T ≤ N →
      0 ≤ rollUp (linearCoeff m N) T d ∧ rollUp (linearCoeff m N) T d ≤ N := by sorry
