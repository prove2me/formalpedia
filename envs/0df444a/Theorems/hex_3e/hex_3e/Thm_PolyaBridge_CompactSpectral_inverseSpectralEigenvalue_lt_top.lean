-- Prove2me | Theorems.hex_3e.hex_3e.Thm_PolyaBridge_CompactSpectral_inverseSpectralEigenvalue_lt_top
-- name    : PolyaBridge.CompactSpectral.inverseSpectralEigenvalue_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:29:01.388781+00:00
-- url     : https://prove2.me/theorems/3e3ea3ce-7ee2-582f-82ec-0f3d6f731605
-- title:
--   Compact Spectral: inverse Spectral Eigenvalue lt top
-- statement:
--   The Compact Spectral construction uses the inverse Spectral Eigenvalue lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4788-L4789
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4788-L4789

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

theorem PolyaBridge.CompactSpectral.inverseSpectralEigenvalue_lt_top (T : H →L[ℝ] H) (j : ℕ) :
    inverseSpectralEigenvalue T j < ⊤ := by sorry
