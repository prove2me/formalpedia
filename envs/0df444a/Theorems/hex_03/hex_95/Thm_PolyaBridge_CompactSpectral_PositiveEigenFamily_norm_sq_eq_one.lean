-- Prove2me | Theorems.hex_03.hex_95.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_norm_sq_eq_one
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.norm_sq_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:58:15.873177+00:00
-- url     : https://prove2.me/theorems/0395a484-e21a-520f-8a3c-68503ac00abd
-- title:
--   Positive Eigen Family: norm sq eq one
-- statement:
--   The Positive Eigen Family construction uses the norm sq eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4537-L4539
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4537-L4539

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

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.norm_sq_eq_one (f : PositiveEigenFamily T n) {i : ℕ} (hi : i < n) :
    ‖f.vectors i‖ ^ 2 = 1 := by sorry
