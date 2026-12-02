-- Prove2me | Theorems.hex_39.hex_c4.Thm_UnitaryProducts_Prose_sharp_evolution_endpoint
-- name    : UnitaryProducts.Prose.sharp_evolution_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:31:53.714243+00:00
-- url     : https://prove2.me/theorems/39c404de-c355-5a26-a684-6b473598a8de
-- title:
--   Prose: sharp evolution endpoint
-- statement:
--   Section 4.2, sharpness example: the evolution endpoint is `exp(-i(T/3)Z)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L53-L67
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L53-L67

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.sharp_evolution_endpoint {T : ℝ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) :
    U T = evol (Matrix.diagonal ![(1 : ℂ), -1]) (T / 3) := by sorry
