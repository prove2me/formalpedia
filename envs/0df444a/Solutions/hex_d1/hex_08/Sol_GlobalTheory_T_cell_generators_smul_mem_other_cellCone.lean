-- Prove2me | solution 1 for GlobalTheory.T.cell_generators_smul_mem_other_cellCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:44:33.336136+00:00
-- url     : https://prove2.me/submissions/fd314f4f-e1ba-4f29-8b8b-e66681733af4

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorsSmulMemOtherCellCone
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_35.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorsSmulMemOtherCellConeStatement
import Theorems.hex_dc.hex_42.Thm_GlobalTheory_PolFan_exists_smul_eq_sum_of_sum_toReal_eq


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] {m m' : ℕ} (δ : Fin m → LinearMap.BilinForm ℤ X) (γ : Fin m' → LinearMap.BilinForm ℤ X)
    (c : Fin m' → ℝ), IsCell bar φ δ → IsCell bar φ γ → (∀ j, 0 ≤ c j) →
    ∑ i, toReal (δ i) = ∑ j, c j • toReal (γ j) →
    ∀ i, ∃ (k : ℕ) (a : Fin m' → ℕ), 0 < k ∧ k • δ i = ∑ j, a j • γ j := by
  first | exact @GlobalTheory.PolFan.exists_smul_eq_sum_of_sum_toReal_eq | exact GlobalTheory.PolFan.exists_smul_eq_sum_of_sum_toReal_eq | (intros; apply GlobalTheory.PolFan.exists_smul_eq_sum_of_sum_toReal_eq <;> assumption)
end _root_.GlobalTheory.T
