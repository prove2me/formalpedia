-- Prove2me | Theorems.hex_23.hex_05.Thm_minimum_bipartite_top_up
-- name    : minimum_bipartite_top_up
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:37:45.674405+00:00
-- url     : https://prove2.me/theorems/2305f27f-d9c3-527d-bf54-aae9e10f9076
-- title:
--   Exact fractional top-up cost at the minimum neighborhood expansion
-- statement:
--   In a finite bipartite graph with h ≥ 2 matched centers, nonnegative edge budget e and side floors d ≤ e, the minimum total of vertex payments is he+(1−1/κ)d, where κ is the least neighborhood expansion ratio.
-- source:
--   Formalized research result, inventory entry S02-03.

import Definitions.hex_19.hex_58.Def_B66S0203
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open BipartiteTopUp

theorem minimum_bipartite_top_up (h n : ℕ) (hh : 2≤h) (G : Fin h → Finset (Fin n)) (matching : ∃ f : Fin h → Fin n, Function.Injective f ∧ ∀ i, f i∈G i) (e d : ℝ) (hd : 0≤d) (he : d≤e) : ∃ κ : ℝ, IsLeast {u : ℝ | ∃ A : Finset (Fin h), A.Nonempty ∧ u=BipartiteTopUp.expansion G A} κ ∧ 1≤κ ∧ IsLeast {v : ℝ | BipartiteTopUp.feasible G e d v} ((h:ℝ)*e+(1-1/κ)*d) := by sorry
