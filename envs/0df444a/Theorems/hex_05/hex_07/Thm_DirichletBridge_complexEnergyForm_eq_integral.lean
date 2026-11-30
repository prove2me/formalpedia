-- Prove2me | Theorems.hex_05.hex_07.Thm_DirichletBridge_complexEnergyForm_eq_integral
-- name    : DirichletBridge.complexEnergyForm_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:41:57.384936+00:00
-- url     : https://prove2.me/theorems/0507b54e-575c-4d54-a882-551f0ff2b3a8
-- title:
--   Dirichlet Bridge: complex Energy Form eq integral
-- statement:
--   The usual complex Dirichlet integral, with the sum of the squared
--   coordinate derivatives rather than the operator norm of a real derivative.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7660-L7669
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7660-L7669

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

theorem DirichletBridge.complexEnergyForm_eq_integral (Ω : Set ℂ) (u v : ComplexH01 Ω) :
    complexEnergyForm Ω u v = ∫ z in Ω,
      star (complexGradient Ω 0 u z) * complexGradient Ω 0 v z +
      star (complexGradient Ω 1 u z) * complexGradient Ω 1 v z := by sorry
