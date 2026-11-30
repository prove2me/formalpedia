-- Prove2me | Theorems.hex_00.hex_b4.Thm_DirichletBridge_continuous_assembleComplexH01
-- name    : DirichletBridge.continuous_assembleComplexH01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:33.92928+00:00
-- url     : https://prove2.me/theorems/00b4950f-33ae-49a3-8583-5e3be18cf32b
-- title:
--   Dirichlet Bridge: continuous assemble Complex H01
-- statement:
--   The Dirichlet Bridge construction uses the continuous assemble Complex H01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7830-L7838
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7830-L7838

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
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.continuous_assembleComplexH01 (Ω : Set ℂ) :
    Continuous (fun p : H01 Ω × H01 Ω => assembleComplexH01 Ω p.1 p.2) := by sorry
