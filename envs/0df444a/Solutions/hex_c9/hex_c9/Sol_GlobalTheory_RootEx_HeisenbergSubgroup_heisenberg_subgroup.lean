-- Prove2me | solution 1 for GlobalTheory.RootEx.HeisenbergSubgroup.heisenberg_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T20:34:13.810173+00:00
-- url     : https://prove2.me/submissions/7038809e-b695-42e5-b7cb-87abcd55adb0

import Mathlib
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeSupportAndFourierRelation
import Definitions.hex_0b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergSubgroupFourierJacobiCommutator
import Theorems.hex_57.hex_17.Thm_GlobalTheory_RootEx_HeisenbergSubgroup_rowE_eq
import Theorems.hex_00.hex_8c.Thm_GlobalTheory_RootEx_HeisenbergSubgroup_colE_eq
import Theorems.hex_0a.hex_43.Thm_GlobalTheory_RootEx_HeisenbergSubgroup_cenM_eq
import Theorems.hex_4b.hex_0d.Thm_GlobalTheory_RootEx_HeisenbergSubgroup_prod_eq
import Theorems.hex_b8.hex_49.Thm_GlobalTheory_RootEx_HeisenbergSubgroup_heis_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.HeisenbergSubgroup
namespace GlobalTheory.RootEx.HeisenbergSubgroup
theorem _root_.solution : ∀ (k : Type) [Field k] (n : Type) [Fintype n] [DecidableEq n] (c ρ : ℕ) (_ : 1 ≤ ρ) (_ : ρ < c), (∃ H : Subgroup (GL (n ⊕ Fin c) k), H ≤ NFJ k n c ρ ∧ ∀ g, g ∈ H ↔ ∃ (u β : n → k) (t : k), g.val = (rowE c ρ u).val * (colE c (ρ + 1) β).val * cenM n c ρ t) ∧ ∀ u β₀ : n → k, (rowE c ρ u * colE c (ρ + 1) β₀).val = cenM n c ρ (u ⬝ᵥ β₀) * (colE c (ρ + 1) β₀ * rowE c ρ u).val := by
  intro k _ n _ _ c ρ _ _
  refine ⟨⟨Heisenberg₂ k n c ρ, heis_le, fun g => ?_⟩, fun u β₀ => ?_⟩
  · constructor
    · rintro ⟨u, β, t, hg⟩
      refine ⟨u, β, t - u ⬝ᵥ β, ?_⟩
      rw [prod_eq, hg]
      congr 1
      ring
    · rintro ⟨u, β, t, hg⟩
      exact ⟨u, β, u ⬝ᵥ β + t, by rw [hg, prod_eq]⟩
  · rw [Units.val_mul, Units.val_mul, rowE_eq, colE_eq, cenM_eq, hM_mul, hM_mul, hM_mul]
    simp only [add_zero, zero_add, dotProduct_zero, zero_dotProduct]
end GlobalTheory.RootEx.HeisenbergSubgroup
