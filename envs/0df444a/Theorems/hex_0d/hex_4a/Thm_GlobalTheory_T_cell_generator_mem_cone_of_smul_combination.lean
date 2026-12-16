-- Prove2me | Theorems.hex_0d.hex_4a.Thm_GlobalTheory_T_cell_generator_mem_cone_of_smul_combination
-- name    : GlobalTheory.T.cell_generator_mem_cone_of_smul_combination
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:06:29.541992+00:00
-- url     : https://prove2.me/theorems/0d4a7bbe-4c03-5228-8194-e1dcd69955f4
-- title:
--   T: cell generator mem cone of smul combination
-- statement:
--   The T construction uses the cell generator mem cone of smul combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellGeneratorMemConeOfSmulCombinationStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellGeneratorMemConeOfSmulCombinationStatement.lean#L7-L11

import Mathlib
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorMemConeOfSmulCombination
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorMemConeOfSmulCombinationStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cell_generator_mem_cone_of_smul_combination : ∀ {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] {m m' : ℕ} (δ : Fin m → LinearMap.BilinForm ℤ X) (γ : Fin m' → LinearMap.BilinForm ℤ X)
    (i : Fin m) (k : ℕ) (a : Fin m' → ℕ), IsCell bar φ δ → IsCell bar φ γ → 0 < k → k • δ i = ∑ j, a j • γ j →
    ∀ j, 0 < a j → ∃ (k' : ℕ) (b : Fin m → ℕ), 0 < k' ∧ k' • γ j = ∑ l, b l • δ l := by sorry
