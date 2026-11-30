-- Prove2me | Theorems.hex_11.hex_ed.Thm_integral_helmholtz_green
-- name    : integral_helmholtz_green
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:54.624137+00:00
-- url     : https://prove2.me/theorems/11ed796f-ccb7-469a-a860-9c8feec99c22
-- title:
--   integral helmholtz green: integral helmholtz green
-- statement:
--   **Green's identity against a compactly supported function.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3686-L3762
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3686-L3762

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_helmholtz_green {k : ℝ} {Ω A : Set ℂ} (hΩ : IsOpen Ω) (hA : IsCompact A)
    (hAΩ : A ⊆ Ω) {w : ℂ → ℂ} (hw : ContDiff ℝ 2 w) (hwA : ∀ z ∉ A, w z = 0) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ Ω) :
    ∫ z, (Laplacian.laplacian w z + (k : ℂ) ^ 2 * w z) * φ z = 0 := by sorry
