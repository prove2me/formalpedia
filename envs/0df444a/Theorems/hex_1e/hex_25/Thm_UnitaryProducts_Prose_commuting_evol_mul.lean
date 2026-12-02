-- Prove2me | Theorems.hex_1e.hex_25.Thm_UnitaryProducts_Prose_commuting_evol_mul
-- name    : UnitaryProducts.Prose.commuting_evol_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:07.007707+00:00
-- url     : https://prove2.me/theorems/1e257ee2-3a30-5952-8be9-68e8b409817b
-- title:
--   Prose: commuting evol mul
-- statement:
--   Commuting Hamiltonians combine inside one exponential.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L28-L32
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L28-L32

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.commuting_evol_mul {A B : 𝕄} (hAB : Commute A B) (a b : ℝ) :
    evol A a * evol B b = evol (a • A + b • B) 1 := by sorry
