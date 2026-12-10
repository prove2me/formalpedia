-- Prove2me | Theorems.hex_05.hex_c2.Thm_ObliviousUnambiguousHierarchy_multi_length_loose_tower_upper_bound
-- name    : ObliviousUnambiguousHierarchy.multi_length_loose_tower_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:36:07.672843+00:00
-- url     : https://prove2.me/theorems/05c2bc8b-e564-5505-8dd3-ee9c76a97044
-- title:
--   Multi length loose tower upper bound: Theorem 3.1(i): General Multi-Length Loose-Tower Round Upper Bound (`R <= d*(h+1)`)
-- statement:
--   Theorem 3.1(i): General Multi-Length Loose-Tower Round Upper Bound (`R <= d*(h+1)`).
--       For ANY depth `d`, max query length `h`, and ANY generator run `S : Nat → (Fin (d*(h+1)) → Bool)`
--       where every active round `t < R` preserves prior witnesses and uncovers at least one missing
--       target `(level, qlen)` slot, necessarily `R ≤ d * (h + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.multi_length_loose_tower_upper_bound` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L574-L593

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.multi_length_loose_tower_upper_bound (d h R : Nat)
    (S : Nat → Fin (d * (h + 1)) → Bool)
    (hmono : ∀ t, t < R → ∀ i, S t i = true → S (t + 1) i = true)
    (hnew : ∀ t, t < R → ∃ k, S t k = false ∧ S (t + 1) k = true) :
    R ≤ d * (h + 1) := by sorry
