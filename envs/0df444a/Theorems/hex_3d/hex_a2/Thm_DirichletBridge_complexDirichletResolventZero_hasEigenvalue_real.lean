-- Prove2me | Theorems.hex_3d.hex_a2.Thm_DirichletBridge_complexDirichletResolventZero_hasEigenvalue_real
-- name    : DirichletBridge.complexDirichletResolventZero_hasEigenvalue_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:55.94703+00:00
-- url     : https://prove2.me/theorems/3da25e81-7904-58c5-9b79-872962dc02b0
-- title:
--   Dirichlet Bridge: complex Dirichlet Resolvent Zero has Eigenvalue real
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Resolvent Zero has Eigenvalue real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7237-L7242
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7237-L7242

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

theorem DirichletBridge.complexDirichletResolventZero_hasEigenvalue_real (Ω : Set ℂ)
    (hbdd : Bornology.IsBounded Ω) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (complexDirichletResolventZero Ω hbdd).toLinearMap μ) :
    (μ.re : ℂ) = μ := by sorry
