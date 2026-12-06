-- Prove2me | Theorems.hex_39.hex_25.Thm_PvsNP_boundary_reduction_preserves_reachability_and_acyclicity
-- name    : PvsNP.boundary_reduction_preserves_reachability_and_acyclicity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:12:12.95659+00:00
-- url     : https://prove2.me/theorems/392589da-29d7-5889-a2ae-c36334fc550f
-- title:
--   Boundary reduction preserves reachability and acyclicity
-- statement:
--   Take a directed graph whose edges are classified as internal edges or seam edges, and retain both endpoints of every seam edge. Form a reduced graph with the seam edges and an edge for each nonempty internal path between retained vertices. For any two retained vertices, a nonempty path in the full graph exists exactly when one exists in the reduced graph. The full graph is acyclic exactly when the internal graph is acyclic and the reduced graph is acyclic on the retained vertices.
-- source:
--   Directed path decomposition at a retained boundary.

import Mathlib

set_option autoImplicit false

theorem PvsNP.boundary_reduction_preserves_reachability_and_acyclicity {Vertex : Type}
    (keep : Vertex → Prop) (inside seam : Vertex → Vertex → Prop)
    (seamKept : ∀ {a b}, seam a b → keep a ∧ keep b) :
    let full := fun a b => inside a b ∨ seam a b
    let reduced := fun a b =>
      (keep a ∧ keep b ∧ Relation.TransGen inside a b) ∨ seam a b
    (∀ a b, keep a → keep b →
      (Relation.TransGen reduced a b ↔ Relation.TransGen full a b)) ∧
    ((∀ v, ¬ Relation.TransGen full v v) ↔
      (∀ v, ¬ Relation.TransGen inside v v) ∧
      (∀ v, keep v → ¬ Relation.TransGen reduced v v)) := by sorry
