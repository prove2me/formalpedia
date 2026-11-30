-- Prove2me | Theorems.hex_2d.hex_45.Thm_DirichletBridge_finrank_complexified_compact_eigenspace
-- name    : DirichletBridge.finrank_complexified_compact_eigenspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:46.916958+00:00
-- url     : https://prove2.me/theorems/2d453570-897f-51d1-9931-53e892a87ca3
-- title:
--   Dirichlet Bridge: finrank complexified compact eigenspace
-- statement:
--   The Dirichlet Bridge construction uses the finrank complexified compact eigenspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7181-L7187
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7181-L7187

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

theorem DirichletBridge.finrank_complexified_compact_eigenspace (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (hT : IsCompactOperator T)
    (μ : ℝ) (hμ : μ ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by sorry
