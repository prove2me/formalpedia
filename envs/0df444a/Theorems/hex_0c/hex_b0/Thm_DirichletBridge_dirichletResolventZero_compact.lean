-- Prove2me | Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
-- name    : DirichletBridge.dirichletResolventZero_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:27.457322+00:00
-- url     : https://prove2.me/theorems/0cb0b468-4fcd-4e7c-8027-2cc601c9efdc
-- title:
--   Dirichlet Bridge: dirichlet Resolvent Zero compact
-- statement:
--   The Dirichlet Bridge construction uses the dirichlet Resolvent Zero compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6454-L6459
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6454-L6459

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace

theorem DirichletBridge.dirichletResolventZero_compact (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    IsCompactOperator (dirichletResolventZero Ω hbdd) := by sorry
