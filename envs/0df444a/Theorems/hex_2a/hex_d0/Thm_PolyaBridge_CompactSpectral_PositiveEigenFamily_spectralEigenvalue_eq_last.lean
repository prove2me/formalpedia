-- Prove2me | Theorems.hex_2a.hex_d0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_eq_last
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.spectralEigenvalue_eq_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:42.311128+00:00
-- url     : https://prove2.me/theorems/2ad0d092-f0f8-4dcf-a4bb-1f0d6a9ac53d
-- title:
--   Positive Eigen Family: spectral Eigenvalue eq last
-- statement:
--   The Positive Eigen Family construction uses the spectral Eigenvalue eq last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4702-L4704
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4702-L4704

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

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.spectralEigenvalue_eq_last (f : PositiveEigenFamily T j) (hj : 0 < j) :
    spectralEigenvalue T j = f.values (j - 1) := by sorry
