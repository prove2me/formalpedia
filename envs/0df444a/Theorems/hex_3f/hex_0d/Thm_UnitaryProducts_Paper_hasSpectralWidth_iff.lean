-- Prove2me | Theorems.hex_3f.hex_0d.Thm_UnitaryProducts_Paper_hasSpectralWidth_iff
-- name    : UnitaryProducts.Paper.hasSpectralWidth_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:18:57.048421+00:00
-- url     : https://prove2.me/theorems/3f0d6783-7e41-5223-ab4d-b78e5a30a88c
-- title:
--   Paper: has Spectral Width iff
-- statement:
--   For a Hermitian matrix, spectral width is exactly the eigenvalue-difference
--   condition of Theorem 4.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L41-L44
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L41-L44

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.hasSpectralWidth_iff {A : 𝕄} (hA : A.IsHermitian) {w : ℝ} :
    HasSpectralWidth A w ↔ ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w := by sorry
