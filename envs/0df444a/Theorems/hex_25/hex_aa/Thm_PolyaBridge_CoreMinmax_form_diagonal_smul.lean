-- Prove2me | Theorems.hex_25.hex_aa.Thm_PolyaBridge_CoreMinmax_form_diagonal_smul
-- name    : PolyaBridge.CoreMinmax.form_diagonal_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:07.145679+00:00
-- url     : https://prove2.me/theorems/25aaca02-bccc-58b8-b7a8-80c807598dcb
-- title:
--   Core Minmax: form diagonal smul
-- statement:
--   The Core Minmax construction uses the form diagonal smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5269-L5272
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5269-L5272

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
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CoreMinmax.form_diagonal_smul (B : V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ) (v : V) :
    B (r • v) (r • v) = r ^ 2 * B v v := by sorry
