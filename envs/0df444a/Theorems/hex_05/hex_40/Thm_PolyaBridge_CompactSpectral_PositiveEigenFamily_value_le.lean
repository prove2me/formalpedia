-- Prove2me | Theorems.hex_05.hex_40.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_value_le
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.value_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:44.768379+00:00
-- url     : https://prove2.me/theorems/0540bce8-11b2-59f2-a779-1bfaab582048
-- title:
--   Positive Eigen Family: value le
-- statement:
--   The Positive Eigen Family construction uses the value le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4548-L4556
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4548-L4556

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

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.value_le (f : PositiveEigenFamily T n) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : i ≤ j) : f.values j ≤ f.values i := by sorry
