-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.E_eq_actM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:25:06.95343+00:00
-- url     : https://prove2.me/submissions/22a3d1b9-1fed-4a3f-a031-0f789cbbc41d

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
import Theorems.hex_99.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_matrixAction_add
import Theorems.hex_b8.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_matrixAction_single
import Theorems.hex_5d.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_matrixAction_smul
import Theorems.hex_94.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_matrix_decomp_lieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {ε : Fin n → Bool}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {D₁ : Submodule ℂ H₁} {E₁ : Fin n → Fin n → Module.End ℂ D₁}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)} {D₂ : Submodule ℂ H₂} {E₂ : Fin n → Fin n → Module.End ℂ D₂}
namespace ReciprocityTheory.ChartRestriction.DS.ICD
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M] (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) :
    E a b = actM E ((1 / 2 : ℂ) • (Matrix.single a b (1 : ℂ) - Jm ε * (Matrix.single a b (1 : ℂ))ᴴ * Jm ε)) +
      Complex.I • actM E ((-Complex.I / 2 : ℂ) •
        (Matrix.single a b (1 : ℂ) + Jm ε * (Matrix.single a b (1 : ℂ))ᴴ * Jm ε)) := by
  rw [← matrixAction_smul, ← matrixAction_add, ← matrix_decomp_lieAlgebra ε (Matrix.single a b (1 : ℂ)), matrixAction_single]
end ReciprocityTheory.ChartRestriction.DS.ICD
