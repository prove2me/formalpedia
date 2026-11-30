-- Prove2me | Theorems.hex_29.hex_f8.Thm_DirichletBridge_domainGradient_coreToH01_coeFn
-- name    : DirichletBridge.domainGradient_coreToH01_coeFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:15.884934+00:00
-- url     : https://prove2.me/theorems/29f8d6a7-224e-5a6d-9c76-4be6d6a6789e
-- title:
--   Dirichlet Bridge: domain Gradient core To H01 coe Fn
-- statement:
--   The Dirichlet Bridge construction uses the domain Gradient core To H01 coe Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7868-L7873
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7868-L7873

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

theorem DirichletBridge.domainGradient_coreToH01_coeFn (Ω : Set ℂ) (i : Fin 2) (u : SmoothCore Ω) :
    domainGradient Ω i (coreToH01 Ω u) =ᵐ[volume.restrict Ω]
      fun z => fderiv ℝ (u : ℂ → ℝ) z (direction i) := by sorry
