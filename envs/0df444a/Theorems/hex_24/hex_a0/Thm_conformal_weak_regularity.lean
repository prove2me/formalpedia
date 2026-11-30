-- Prove2me | Theorems.hex_24.hex_a0.Thm_conformal_weak_regularity
-- name    : conformal_weak_regularity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:42.827228+00:00
-- url     : https://prove2.me/theorems/24a0074b-f922-5e5d-901d-f53a07e8ba1c
-- title:
--   conformal weak regularity: conformal weak regularity
-- statement:
--   **Regularity of weak solutions on a conformal image of the disk.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7285-L7384
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7285-L7384

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem conformal_weak_regularity {R0 : ℝ} (hR0 : 1 < R0) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 R0)) (hinj : InjOn G (ball 0 R0)) {k : ℝ} {u : ℂ → ℝ}
    (hum : StronglyMeasurable u) (hu : MemLp u 2 (volume.restrict (G '' ball 0 1)))
    (hw : WeakDirichletHelmholtz G 1 k u) :
    ∃ (V : Set ℂ) (φ : ℂ → ℝ), IsOpen V ∧ G '' closedBall 0 1 ⊆ V ∧ ContDiffOn ℝ 1 φ V ∧
      ContDiffOn ℝ 2 φ (G '' ball 0 1) ∧
      (∀ z ∈ G '' ball 0 1, Laplacian.laplacian φ z + k ^ 2 * φ z = 0) ∧
      (∀ z ∈ G '' sphere 0 1, φ z = 0) ∧ u =ᵐ[volume.restrict (G '' ball 0 1)] φ := by sorry
