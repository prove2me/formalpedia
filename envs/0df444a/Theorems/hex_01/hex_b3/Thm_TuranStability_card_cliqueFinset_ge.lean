-- Prove2me | Theorems.hex_01.hex_b3.Thm_TuranStability_card_cliqueFinset_ge
-- name    : TuranStability.card_cliqueFinset_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:16.22781+00:00
-- url     : https://prove2.me/theorems/01b3efdc-c72a-5270-8139-0c4fce5efa6d
-- title:
--   Turan Stability: card clique Finset ge
-- statement:
--   **Clique counting lemma.** If `s : Fin r → Finset α` are pairwise disjoint sets of vertices,
--   every two of them `ε`-uniform with edge density at least `d + ε`, and `2 r ε ≤ d ^ (r - 1)`,
--   then `G` has at least `d ^ (r choose 2) / 2 ^ r · ∏ i, #(s i)` cliques of size `r`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L103-L109
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L103-L109

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_ee.hex_fb.Thm_TuranStability_CliqueCounting_card_cliqueFinset_ge

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.card_cliqueFinset_ge [Fintype α] [DecidableEq α] {r : ℕ} (s : Fin r → Finset α)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤ #(G.cliqueFinset r) := by sorry
