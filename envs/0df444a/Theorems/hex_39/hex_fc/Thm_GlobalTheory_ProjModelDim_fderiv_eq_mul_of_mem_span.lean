-- Prove2me | Theorems.hex_39.hex_fc.Thm_GlobalTheory_ProjModelDim_fderiv_eq_mul_of_mem_span
-- name    : GlobalTheory.ProjModelDim.fderiv_eq_mul_of_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:40.241048+00:00
-- url     : https://prove2.me/theorems/39fceb91-0f99-422a-b56a-95af04b0ac97
-- title:
--   Proj Model Dim: fderiv eq mul of mem span
-- statement:
--   The Proj Model Dim construction uses the fderiv eq mul of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/FderivEqMulOfMemSpan.lean#L145-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/FderivEqMulOfMemSpan.lean#L145-L180

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ProjModelDim
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}

theorem GlobalTheory.ProjModelDim.fderiv_eq_mul_of_mem_span {κ : Type} (θ : κ → E → ℂ) (hθ : ∀ c, Differentiable ℂ (θ c)) (c : κ) {z ξ : E}
    (hc : θ c z ≠ 0) (h0 : ∀ c', fderiv ℂ (fun w => θ c' w / θ c w) z ξ = 0) (f : E → ℂ)
    (hf : f ∈ Submodule.span ℂ (Set.range θ)) :
    DifferentiableAt ℂ f z ∧ fderiv ℂ f z ξ = fderiv ℂ (θ c) z ξ / θ c z * f z := by sorry
