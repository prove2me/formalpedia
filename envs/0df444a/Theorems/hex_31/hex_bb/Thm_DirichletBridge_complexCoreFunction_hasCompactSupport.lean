-- Prove2me | Theorems.hex_31.hex_bb.Thm_DirichletBridge_complexCoreFunction_hasCompactSupport
-- name    : DirichletBridge.complexCoreFunction_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:42:30.425062+00:00
-- url     : https://prove2.me/theorems/31bbc16a-90db-47d1-9d6c-5a8e4e6deee2
-- title:
--   Dirichlet Bridge: complex Core Function has Compact Support
-- statement:
--   The Dirichlet Bridge construction uses the complex Core Function has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7770-L7776
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7770-L7776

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

theorem DirichletBridge.complexCoreFunction_hasCompactSupport (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) :
    HasCompactSupport (complexCoreFunction Ω p) := by sorry
