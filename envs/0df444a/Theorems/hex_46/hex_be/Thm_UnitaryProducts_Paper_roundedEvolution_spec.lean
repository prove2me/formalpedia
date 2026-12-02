-- Prove2me | Theorems.hex_46.hex_be.Thm_UnitaryProducts_Paper_roundedEvolution_spec
-- name    : UnitaryProducts.Paper.roundedEvolution_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:36.451317+00:00
-- url     : https://prove2.me/theorems/46be632d-59b6-558c-8c54-f06347a01e67
-- title:
--   Paper: rounded Evolution spec
-- statement:
--   The rounded evolution satisfies (2.1), without regularity assumptions on `H`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L142-L150
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L142-L150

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

theorem UnitaryProducts.Paper.roundedEvolution_spec {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) :
    IsEvolution (fun t ↦ H (sample T (t / T))) (roundedEvolution H T) 0 T := by sorry
