-- Prove2me | Theorems.hex_1c.hex_8a.Thm_UnitaryProducts_Paper_exists_unique_continuous_evolution_interval
-- name    : UnitaryProducts.Paper.exists_unique_continuous_evolution_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:40:50.001093+00:00
-- url     : https://prove2.me/theorems/1c8ab666-e9d9-554e-9a68-86894f6c5ff0
-- title:
--   Paper: exists unique continuous evolution interval
-- statement:
--   Existence and uniqueness among continuous matrix solutions, before their unitarity is
--   imposed, as asserted in the existence paragraph of §2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L156-L167
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L156-L167

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.exists_unique_continuous_evolution_interval (H : ℝ → 𝕄) (a b : ℝ) (hab : a ≤ b)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian) (hreg : IsRegulated H a b) :
    ∃ U : ℝ → 𝕄, IsEvolution H U a b ∧
      ∀ (V : ℝ → 𝕄) (S : Set ℝ), S.Countable → ContinuousOn V (Icc a b) → V a = 1 →
        (∀ t ∈ Ioo a b, t ∉ S → HasDerivWithinAt V (-I • (H t * V t)) (Icc a b) t) →
        EqOn V U (Icc a b) := by sorry
