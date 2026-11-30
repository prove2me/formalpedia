-- Prove2me | Theorems.hex_11.hex_ea.Thm_main_counting
-- name    : main_counting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:45:18.129316+00:00
-- url     : https://prove2.me/theorems/11ea573a-3590-44f6-b3c8-4edd2db591b4
-- title:
--   main counting: main counting
-- statement:
--   Inclusive spectral counting, with multiplicity, for the same Dirichlet operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8591-L8595
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8591-L8595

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
noncomputable section
noncomputable section
noncomputable section

theorem main_counting (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (E : ℝ) (hE : 0 < E) :
    (DirichletBridge.spectralDirichletCountingFunction Ω hbdd E : ℝ) <
      (MeasureTheory.volume Ω).toReal * E / (4 * Real.pi) := by sorry
