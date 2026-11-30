-- Prove2me | Theorems.hex_10.hex_1b.Thm_DirichletBridge_coreToH01_injective
-- name    : DirichletBridge.coreToH01_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:26.621664+00:00
-- url     : https://prove2.me/theorems/101bf94f-3e8e-4223-8705-ae9e964b1452
-- title:
--   Dirichlet Bridge: core To H01 injective
-- statement:
--   The Dirichlet Bridge construction uses the core To H01 injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5569-L5575
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5569-L5575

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
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace

theorem DirichletBridge.coreToH01_injective (Ω : Set ℂ) : Function.Injective (coreToH01 Ω) := by sorry
