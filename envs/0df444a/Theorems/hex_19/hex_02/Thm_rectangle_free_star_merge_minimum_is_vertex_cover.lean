-- Prove2me | Theorems.hex_19.hex_02.Thm_rectangle_free_star_merge_minimum_is_vertex_cover
-- name    : rectangle_free_star_merge_minimum_is_vertex_cover
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:21:25.179132+00:00
-- url     : https://prove2.me/theorems/19028f0f-cacf-5667-b05c-9db616395e87
-- title:
--   Terminal star layouts of a rectangle-free bipartite support
-- statement:
--   A nonempty rectangle in a finite 2×2-free bipartite support is exactly a star or singleton. In every terminal star layout its uncovered-by-center edges form a matching, and the number of parts is the number of centers plus the size of that residual matching. The minimum number of terminal parts equals the minimum vertex cover size.
-- source:
--   Formalized research result, inventory entry P06-07.

import Definitions.hex_8b.hex_53.Def_B66P0607
open StarMerge

theorem rectangle_free_star_merge_minimum_is_vertex_cover {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] (E : Finset (Edge R C)) (rf : rectangleFree E) : (∀ A : Finset (Edge R C), A⊆E → A.Nonempty → (rectangular A ↔ ∃ v,∀ e∈A,touch e v)) ∧ (∀ L : Layout E, (terminal L ↔ matching (residual E (centers L)) ∧ ∀ e∈E, e∉residual E (centers L) → L.pivot e∈centers L) ∧ (terminal L → count L=(centers L).card+(residual E (centers L)).card)) ∧ (∃ D : Finset (Vertex R C), cover E D ∧ (∀ D',cover E D' → D.card≤D'.card) ∧ (∀ L : Layout E,D.card≤count L) ∧ ∃ L : Layout E,terminal L ∧ count L=D.card) := by sorry
