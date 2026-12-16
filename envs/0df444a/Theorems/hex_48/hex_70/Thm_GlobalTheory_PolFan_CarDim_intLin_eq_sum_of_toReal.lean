-- Prove2me | Theorems.hex_48.hex_70.Thm_GlobalTheory_PolFan_CarDim_intLin_eq_sum_of_toReal
-- name    : GlobalTheory.PolFan.CarDim.intLin_eq_sum_of_toReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:00:50.607477+00:00
-- url     : https://prove2.me/theorems/4870ba59-821c-5d41-9d72-307347fabab1
-- title:
--   Car Dim: int Lin eq sum of to Real
-- statement:
--   The Car Dim construction uses the int Lin eq sum of to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L75-L84

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_07.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellOfQuotientCellRadicalPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CarDim

theorem GlobalTheory.PolFan.CarDim.intLin_eq_sum_of_toReal {X : Type} [AddCommGroup X] {m : ℕ} (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ)
    (β : LinearMap.BilinForm ℤ X) (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (h : toReal β = ∑ i, c i • toReal (γ i)) :
    (ℓ β : ℝ) = ∑ i, c i * (ℓ (γ i) : ℝ) := by sorry
