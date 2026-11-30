-- Prove2me | solution 1 for GlobalTheory.ThFr.IsProportional.add_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:40:28.275656+00:00
-- url     : https://prove2.me/submissions/461cb1fa-6f3d-46d1-8145-f70e3a4b61ab

import Mathlib
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_7c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceFiniteIndex
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_f4.hex_75.Thm_GlobalTheory_ThFr_canFn_eq_canTh_mulVec
import Theorems.hex_81.hex_4e.Thm_GlobalTheory_CanTh_canTh_add_int
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
variable {idx} {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {κ : ℂ} {a b a' b' : Fin g → ℝ}
namespace GlobalTheory.ThFr
namespace IsProportional
theorem _root_.solution (h : IsProportional X idx κ bas a b bas' a' b') (n m : Fin g → ℤ) :
    IsProportional X idx (κ * cexp (2 * π * I * ((a' ⬝ᵥ fun i => (m i : ℝ) : ℝ) : ℂ)) ^ 2) bas a b
      bas' (a' + fun i => (n i : ℝ)) (b' + fun i => (m i : ℝ)) := by
  intro x hx
  obtain ⟨μ, hμ, hf⟩ := h x hx
  refine ⟨cexp (2 * π * I * ((a' ⬝ᵥ fun i => (m i : ℝ) : ℝ) : ℂ)) * μ, ?_, fun z => ?_⟩
  · linear_combination (cexp (2 * π * I * ((a' ⬝ᵥ fun i => (m i : ℝ) : ℝ) : ℂ))) ^ 2 * hμ
  · rw [canFn_eq_canTh_mulVec, GlobalTheory.CanTh.canTh_add_int, ← canFn_eq_canTh_mulVec, hf z]
    ring
end IsProportional
end GlobalTheory.ThFr
