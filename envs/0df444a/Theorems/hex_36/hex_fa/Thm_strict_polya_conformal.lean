-- Prove2me | Theorems.hex_36.hex_fa.Thm_strict_polya_conformal
-- name    : strict_polya_conformal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:51:43.844055+00:00
-- url     : https://prove2.me/theorems/36fa03e8-8b80-560a-bfed-7b1b05072ada
-- title:
--   strict polya conformal: strict polya conformal
-- statement:
--   **Strict Pólya inequality for conformal images of the disk.** If `G` is holomorphic and
--   injective on the unit disk
--   and `Ω = G(𝔻)` is bounded, then `4πj < |Ω| λ_j(Ω)` for every `j ≥ 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3649-L3731
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3649-L3731

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric

theorem strict_polya_conformal (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hbdd : Bornology.IsBounded (G '' ball 0 1)) (j : ℕ)
    (hj : 1 ≤ j) :
    ENNReal.ofReal (4 * π * j) < volume (G '' ball 0 1) * dirichletEigenvalue (G '' ball 0 1) j := by sorry
