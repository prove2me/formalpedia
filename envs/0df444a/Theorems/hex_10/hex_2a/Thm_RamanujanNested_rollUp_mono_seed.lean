-- Prove2me | Theorems.hex_10.hex_2a.Thm_RamanujanNested_rollUp_mono_seed
-- name    : RamanujanNested.rollUp_mono_seed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:31.170801+00:00
-- url     : https://prove2.me/theorems/102aa59e-a856-4472-ad7b-53848ab6b881
-- title:
--   Ramanujan Nested: roll Up mono seed
-- statement:
--   **Monotonicity in the seed**, complementing `rollUp_seed_one_step_mono`'s
--   monotonicity in depth. For nonnegative coefficients, replacing the tail seed
--   `T` by a larger value can only increase (never decrease) every truncation.
--   This is the fact Appendix A.1's Table 3 ("tail-independence") invokes
--   informally — "the map `T ↦ R_1^{(d)}(T)` is monotone increasing" — made
--   precise here; `UnboundedChain.lean`'s `rollUp_classicalCoeff_le_of_tail_le`
--   specializes it to the classical family to recover the table's actual claim.
--   Stated with `a` quantified inside the induction, same reason as
--   `rollUp_seed_one_step_mono`: the inductive step needs the claim for the
--   *shifted* coefficient sequence, not just the original `a`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Monotone.lean#L65-L80
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Monotone.lean#L65-L80

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_mono_seed :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → ∀ (T1 T2 : ℝ), T1 ≤ T2 →
      rollUp a T1 d ≤ rollUp a T2 d := by sorry
