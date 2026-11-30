-- Prove2me | Theorems.hex_1f.hex_82.Thm_Nikodym_LowerBound_cum_mul_choose_le
-- name    : Nikodym.LowerBound.cum_mul_choose_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:11.868126+00:00
-- url     : https://prove2.me/theorems/1f82658d-42f9-5506-9d75-143f1294a4ac
-- title:
--   Lower Bound: cum mul choose le
-- statement:
--   Blueprint H03: the normalized cumulative inequality for a divisor-closed set,
--   `cum(u) * (t + d).choose d ≤ cum(t) * (u + d).choose d` for `t ≤ u`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L145-L158
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L145-L158

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.cum_mul_choose_le (S : Set (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin d → ℕ, (∀ i, β i ≤ α i) → β ∈ S) {t u : ℕ} (htu : t ≤ u) :
    cum S u * (t + d).choose d ≤ cum S t * (u + d).choose d := by sorry
