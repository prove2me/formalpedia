-- Prove2me | Theorems.hex_11.hex_57.Thm_DirichletBridge_complexEnergyForm_self_eq_gradient_norm
-- name    : DirichletBridge.complexEnergyForm_self_eq_gradient_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:11.823292+00:00
-- url     : https://prove2.me/theorems/1157ac72-a53e-5653-8843-5919b05cff7d
-- title:
--   Dirichlet Bridge: complex Energy Form self eq gradient norm
-- statement:
--   The Dirichlet Bridge construction uses the complex Energy Form self eq gradient norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7641-L7647
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7641-L7647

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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexEnergyForm_self_eq_gradient_norm (Ω : Set ℂ) (u : ComplexH01 Ω) :
    (complexEnergyForm Ω u u).re =
      ‖complexGradient Ω 0 u‖ ^ 2 + ‖complexGradient Ω 1 u‖ ^ 2 := by sorry
