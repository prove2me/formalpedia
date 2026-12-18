-- Prove2me | Theorems.hex_15.hex_bf.Thm_NatInvMeasMWU_lemma_5_6
-- name    : NatInvMeasMWU.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:51.125809+00:00
-- url     : https://prove2.me/theorems/15bf1e33-2d4e-5d06-b98c-8379657c13b1
-- title:
--   Lemma 5.6 — a continuous map of a disk, injective on the boundary circle, covers the bounded complementary components of the boundary image
-- statement:
--   Let $E$ be homeomorphic, via $h$, to the closed unit disk $D\subseteq\mathbb R^2$, with boundary $T=h(S^1)$. Let $G:E\to\mathbb R^2$ be continuous and injective on $T$. Then every point $z\notin G(T)$ whose connected component in $\mathbb R^2\setminus G(T)$ is bounded lies in $G(E)$; that is, every bounded component of $\mathbb R^2\setminus G(T)$ is contained in $G(E)$.
--
--   Differences from the source:
--   - generalization: C the bounded component of ℝ² ∖ G(T) → every bounded connected component of ℝ² ∖ G(T); reason: by the Jordan curve theorem there is exactly one bounded component, so this is the same statement; the Lean form does not presuppose the Jordan curve theorem
--   - encoding: G maps T homeomorphically onto its image → G continuous and injective on T; reason: a continuous injection of the compact set T into the Hausdorff plane is a homeomorphism onto its image
-- source:
--   arXiv:2607.21805v1, Lemma 5.6, p. 13 (PDF 14)

import Mathlib

set_option autoImplicit false

namespace NatInvMeasMWU

/-- **Lemma 5.6** (arXiv:2607.21805v1, p. 13 (PDF 14)). Let `E` be homeomorphic (via `h`) to the
closed unit disk `D ⊆ ℝ²`, with boundary `T = h(S¹)`. Let `G : E → ℝ²` be continuous and injective
on `T` (so `G` maps the compact set `T` homeomorphically onto the Jordan curve `G(T)`). Then every
bounded connected component `C` of `ℝ² ∖ G(T)` is contained in `G(E)`: every point `z ∉ G(T)`
whose component in `ℝ² ∖ G(T)` is bounded lies in the range of `G`. -/
theorem lemma_5_6 {E : Type*} [TopologicalSpace E]
    (h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ E)
    (G : E → EuclideanSpace ℝ (Fin 2)) (hG : Continuous G)
    (hinj : Set.InjOn G (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1})) :
    ∀ z ∉ G '' (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1}),
      Bornology.IsBounded
          (connectedComponentIn (G '' (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1}))ᶜ z) →
        z ∈ Set.range G := by sorry

end NatInvMeasMWU
