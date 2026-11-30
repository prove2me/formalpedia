-- Prove2me | Theorems.hex_18.hex_d8.Thm_DirichletBridge_ofRealL2_inner
-- name    : DirichletBridge.ofRealL2_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:24.876306+00:00
-- url     : https://prove2.me/theorems/18d865a9-1f8a-554b-b322-e00c52741b42
-- title:
--   Dirichlet Bridge: of Real L2 inner
-- statement:
--   The Dirichlet Bridge construction uses the of Real L2 inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6938-L6948
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6938-L6948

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.ofRealL2_inner (Ω : Set ℂ) (f g : DomainL2 Ω) :
    ⟪ofRealL2 Ω f, ofRealL2 Ω g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by sorry
