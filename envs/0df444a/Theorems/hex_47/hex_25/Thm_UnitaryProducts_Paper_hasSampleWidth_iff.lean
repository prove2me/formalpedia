-- Prove2me | Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
-- name    : UnitaryProducts.Paper.hasSampleWidth_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:17:28.531687+00:00
-- url     : https://prove2.me/theorems/472517d5-a6af-53aa-b49f-5b12aa137f8b
-- title:
--   Paper: has Sample Width iff
-- statement:
--   Sample spectral width is equivalent to the eigenvalue-difference bound at every sample.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L55-L64
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L55-L64

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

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

theorem UnitaryProducts.Paper.hasSampleWidth_iff {H : ℝ → 𝕄} (hH : IsTimeDepHamiltonian H)
    {T : ℕ} {w : ℝ} : HasSampleWidth H T w ↔
      ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hj)).eigenvalues p -
          (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w := by sorry
