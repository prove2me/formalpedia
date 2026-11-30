-- Prove2me | Theorems.hex_45.hex_ac.Thm_DirichletBridge_inner_domainL2
-- name    : DirichletBridge.inner_domainL2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:35.224452+00:00
-- url     : https://prove2.me/theorems/45ac4f31-f108-56f6-bf89-2ac067ad372c
-- title:
--   Dirichlet Bridge: inner domain L2
-- statement:
--   The Dirichlet Bridge construction uses the inner domain L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4222-L4225
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4222-L4225

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.inner_domainL2 (Ω : Set ℂ) (f g : DomainL2 Ω) :
    ⟪f, g⟫_ℝ = ∫ z, f z * g z ∂(volume.restrict Ω) := by sorry
