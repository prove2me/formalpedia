-- Prove2me | Theorems.hex_09.hex_42.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_antitoneOn_values
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.antitoneOn_values
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:58:17.864923+00:00
-- url     : https://prove2.me/theorems/094245f7-539d-541a-ad12-1aa7720db7ee
-- title:
--   Positive Eigen Family: antitone On values
-- statement:
--   The Positive Eigen Family construction uses the antitone On values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4558-L4561
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4558-L4561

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
variable {T : H →L[ℝ] H} {n : ℕ}

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.antitoneOn_values (f : PositiveEigenFamily T n) :
    AntitoneOn f.values (Iio n) := by sorry
