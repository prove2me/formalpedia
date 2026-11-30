-- Prove2me | Theorems.hex_3f.hex_4a.Thm_DirichletBridge_norm_value_dilationH01
-- name    : DirichletBridge.norm_value_dilationH01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:28.893555+00:00
-- url     : https://prove2.me/theorems/3f4a4bd9-3ec9-55d8-8b7f-ab82a3787c3a
-- title:
--   Dirichlet Bridge: norm value dilation H01
-- statement:
--   The Dirichlet Bridge construction uses the norm value dilation H01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6400-L6415
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6400-L6415

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.norm_value_dilationH01 (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : H01 Ω) :
    ‖value Ω u‖ = R * ‖value unitDisk (dilationH01 Ω R hR hΩ u)‖ := by sorry
