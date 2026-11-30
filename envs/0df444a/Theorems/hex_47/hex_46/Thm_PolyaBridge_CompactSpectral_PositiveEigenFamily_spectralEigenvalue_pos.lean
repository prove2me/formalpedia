-- Prove2me | Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.spectralEigenvalue_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:49.890125+00:00
-- url     : https://prove2.me/theorems/47469986-dae3-5fcf-983b-26402cbb6b25
-- title:
--   Positive Eigen Family: spectral Eigenvalue pos
-- statement:
--   The Positive Eigen Family construction uses the spectral Eigenvalue pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4711-L4714
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4711-L4714

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {j : ℕ}

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.spectralEigenvalue_pos (f : PositiveEigenFamily T j) (hj : 0 < j) :
    0 < spectralEigenvalue T j := by sorry
