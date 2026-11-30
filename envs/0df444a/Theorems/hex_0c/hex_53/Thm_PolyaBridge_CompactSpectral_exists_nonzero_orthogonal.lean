-- Prove2me | Theorems.hex_0c.hex_53.Thm_PolyaBridge_CompactSpectral_exists_nonzero_orthogonal
-- name    : PolyaBridge.CompactSpectral.exists_nonzero_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:58:13.01425+00:00
-- url     : https://prove2.me/theorems/0c538d62-6e04-5deb-b454-eaecf39d15af
-- title:
--   Compact Spectral: exists nonzero orthogonal
-- statement:
--   An infinite-dimensional inner-product space has a nonzero vector orthogonal to
--   any prescribed finite family.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4496-L4518
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4496-L4518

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

theorem PolyaBridge.CompactSpectral.exists_nonzero_orthogonal (hInfinite : ¬ Module.Finite ℝ H)
    (e : ℕ → H) (n : ℕ) :
    ∃ x : H, x ≠ 0 ∧ ∀ i < n, ⟪e i, x⟫_ℝ = 0 := by sorry
