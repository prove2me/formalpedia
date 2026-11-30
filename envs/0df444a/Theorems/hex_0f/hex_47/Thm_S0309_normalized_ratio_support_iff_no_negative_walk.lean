-- Prove2me | Theorems.hex_0f.hex_47.Thm_S0309_normalized_ratio_support_iff_no_negative_walk
-- name    : S0309.normalized_ratio_support_iff_no_negative_walk
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:41:32.955139+00:00
-- url     : https://prove2.me/theorems/0f473a80-1f9c-5465-a3be-8540ed2cbc18
-- title:
--   Positive supports of normalized one-sided ratio systems on finite directed graphs
-- statement:
--   Let a finite directed graph have positive real edge multipliers. A nonempty prescribed set is exactly the positive support of normalized nonnegative weights satisfying w(b) ≤ c(a,b)w(a) on all edges if and only if the set is predecessor closed and every directed closed walk inside the set has nonnegative log cost. No connectivity assumption is required.
-- source:
--   Formalized research result, inventory entry S03-09.

import Definitions.hex_22.hex_05.Def_B66S0309
open S0309

theorem S0309.normalized_ratio_support_iff_no_negative_walk {V : Type} [Fintype V] (E : V → V → Prop) (c : V → V → ℝ) (P : V → Prop) (hne : ∃ a, P a) (pos : ∀ a b, E a b → 0 < c a b) : (∃ w : V → ℝ, (∀ a, 0 ≤ w a) ∧ (∀ a, 0 < w a ↔ P a) ∧ (∑ a, w a) = 1 ∧ ∀ a b, E a b → w b ≤ c a b * w a) ↔ S0309.PredecessorClosed E P ∧ S0309.NoNegative (S0309.internal E P) (fun a b => Real.log (c a.val b.val)) := by sorry
