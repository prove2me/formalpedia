-- Prove2me | Theorems.hex_3c.hex_e2.Thm_P2M_integral_green_disk_zero__146981666de2
-- name    : P2M_integral_green_disk_zero__146981666de2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:09:33.172137+00:00
-- url     : https://prove2.me/theorems/3ce27126-96a7-504f-886f-3944fb318076
-- title:
--   P2 M integral green disk zero  146981666de2: P2 M integral green disk zero  146981666de2
-- statement:
--   **Green's second identity on the disk** when the Green current vanishes on `𝕋`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7891-L7923
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7891-L7923

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem P2M_integral_green_disk_zero__146981666de2 {O : Set ℂ} (hO : IsOpen O) (hDO : closedBall (0 : ℂ) 1 ⊆ O)
    {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O) (hΨ2 : ContDiffOn ℝ 2 Ψ (ball 0 1))
    (hW : ContDiffOn ℝ 2 W O) {M : ℝ}
    (hΔΨ : ∀ z ∈ ball (0 : ℂ) 1, |Laplacian.laplacian Ψ z| ≤ M)
    (hJ0 : ∀ v, ∀ z ∈ sphere (0 : ℂ) 1, greenJ Ψ W v z = 0) :
    ∫ z in ball (0 : ℂ) 1, (Ψ z * Laplacian.laplacian W z - W z * Laplacian.laplacian Ψ z) =
      0 := by sorry

alias «integral_green_disk_zero'» := P2M_integral_green_disk_zero__146981666de2
