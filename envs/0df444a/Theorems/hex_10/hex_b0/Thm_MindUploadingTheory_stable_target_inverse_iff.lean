-- Prove2me | Theorems.hex_10.hex_b0.Thm_MindUploadingTheory_stable_target_inverse_iff
-- name    : MindUploadingTheory.stable_target_inverse_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:47:22.991833+00:00
-- url     : https://prove2.me/theorems/10b01964-e32a-55fa-b9f6-2e95e3f62d48
-- title:
--   Stable target recovery on the measurement image
-- statement:
--   Let X be any admissible state set, possibly empty, g its measurement map into a metric space Y, and h its target map into a metric space Z. For c>0, an exact 1/c-Lipschitz decoder on the measurement image exists precisely when every pair of admissible states satisfies c d(hx,hx') ≤ d(gx,gx'). A state may include unknown nuisance parameters jointly with the physical state.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), D01-L2; constrained-state and joint-nuisance formulation. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal.

import Mathlib.Topology.MetricSpace.Basic

namespace MindUploadingTheory

theorem stable_target_inverse_iff
    {X Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (g : X → Y) (h : X → Z) (c : ℝ) (hc : 0 < c) :
    (∃ D : Set.range g → Z,
      (∀ x : X, D ⟨g x, ⟨x, rfl⟩⟩ = h x) ∧
      (∀ u v : Set.range g,
        dist (D u) (D v) ≤ dist (u : Y) (v : Y) / c)) ↔
    (∀ x x' : X, c * dist (h x) (h x') ≤ dist (g x) (g x')) := by sorry

end MindUploadingTheory
