-- Prove2me | Theorems.hex_1a.hex_8f.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_pos
-- name    : PolyaBridge.CompactSpectral.spectralEigenvalue_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:33.415127+00:00
-- url     : https://prove2.me/theorems/1a8f448f-2af4-5d23-829a-c5508150b8b3
-- title:
--   Compact Spectral: spectral Eigenvalue pos
-- statement:
--   The Compact Spectral construction uses the spectral Eigenvalue pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4744-L4751
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4744-L4751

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

theorem PolyaBridge.CompactSpectral.spectralEigenvalue_pos {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) {j : ℕ} (hj : 0 < j) :
    0 < spectralEigenvalue T j := by sorry
