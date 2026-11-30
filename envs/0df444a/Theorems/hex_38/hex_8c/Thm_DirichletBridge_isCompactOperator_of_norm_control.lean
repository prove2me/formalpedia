-- Prove2me | Theorems.hex_38.hex_8c.Thm_DirichletBridge_isCompactOperator_of_norm_control
-- name    : DirichletBridge.isCompactOperator_of_norm_control
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:16.108201+00:00
-- url     : https://prove2.me/theorems/388c33cf-9509-555f-b22b-0035c4e3cf93
-- title:
--   Dirichlet Bridge: is Compact Operator of norm control
-- statement:
--   Compactness passes through an actual uniform norm comparison.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5840-L5890
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5840-L5890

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
variable {V W₁ W₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

theorem DirichletBridge.isCompactOperator_of_norm_control (J₁ : V →L[ℝ] W₁)
    (J₂ : V →L[ℝ] W₂) (hJ₂ : IsCompactOperator J₂)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ v, ‖J₁ v‖ ≤ C * ‖J₂ v‖) :
    IsCompactOperator J₁ := by sorry
