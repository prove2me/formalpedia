-- Prove2me | Theorems.hex_13.hex_f1.Thm_DirichletBridge_assembleComplexH01_parts
-- name    : DirichletBridge.assembleComplexH01_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:18.323672+00:00
-- url     : https://prove2.me/theorems/13f18161-31f6-57e3-9404-8f7a2be3f2e3
-- title:
--   Dirichlet Bridge: assemble Complex H01 parts
-- statement:
--   The Dirichlet Bridge construction uses the assemble Complex H01 parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7446-L7455
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7446-L7455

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

theorem DirichletBridge.assembleComplexH01_parts (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (x : ComplexH01 Ω) :
    assembleComplexH01 Ω (realH01Part Ω hΩ x) (imagH01Part Ω hΩ x) = x := by sorry
