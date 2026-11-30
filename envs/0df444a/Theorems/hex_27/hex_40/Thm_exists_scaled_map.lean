-- Prove2me | Theorems.hex_27.hex_40.Thm_exists_scaled_map
-- name    : exists_scaled_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:29:44.73348+00:00
-- url     : https://prove2.me/theorems/2740ac65-805e-5fb9-bc1f-9c1e89bcef5b
-- title:
--   exists scaled map: exists scaled map
-- statement:
--   The rescaled map `η ↦ F(rη)` on a disk slightly larger than `𝔻`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1453-L1474
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1453-L1474

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem exists_scaled_map {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hDU : closedBall (0 : ℂ) r ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U) :
    ∃ R0 > 1, ball (0 : ℂ) (r * R0) ⊆ U ∧
      DifferentiableOn ℂ (fun η => F (r * η)) (ball 0 R0) ∧
      InjOn (fun η => F (r * η)) (ball 0 R0) ∧
      (fun η => F (r * η)) '' ball 0 1 = F '' ball 0 r ∧
      (fun η => F (r * η)) '' closedBall 0 1 = F '' closedBall 0 r ∧
      (fun η => F (r * η)) '' sphere 0 1 = F '' sphere 0 r := by sorry
