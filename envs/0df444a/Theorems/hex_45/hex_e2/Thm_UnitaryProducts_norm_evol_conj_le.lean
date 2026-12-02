-- Prove2me | Theorems.hex_45.hex_e2.Thm_UnitaryProducts_norm_evol_conj_le
-- name    : UnitaryProducts.norm_evol_conj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:16:45.012734+00:00
-- url     : https://prove2.me/theorems/45e28f9f-6b24-552b-a8fa-f6185581f6c1
-- title:
--   Unitary Products: norm evol conj le
-- statement:
--   Unitary conjugation does not increase the operator norm (Mathlib's `CStarRing` unitary
--   invariance, with `evol_mem_unitary`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeriesIdentity.lean#L37-L40
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeriesIdentity.lean#L37-L40

module
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set UnitaryProducts.Corrector MeasureTheory Real
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_evol_conj_le {A : 𝕄} (hA : A.IsHermitian) (X : 𝕄) (t : ℝ) :
    ‖evol A (-t) * X * evol A t‖ ≤ ‖X‖ := by sorry
