-- Prove2me | Theorems.hex_48.hex_50.Thm_GlobalTheory_GeneratorNorm_frames_eq
-- name    : GlobalTheory.GeneratorNorm.frames_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:40:42.049161+00:00
-- url     : https://prove2.me/theorems/4850f14c-ee53-53d2-8af1-ddd9e1f227c2
-- title:
--   Generator Norm: frames eq
-- statement:
--   The Generator Norm construction uses the frames eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaL2FamilyUniformCompare.lean#L33-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaL2FamilyUniformCompare.lean#L33-L62

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2FamilyUniformCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.GeneratorNorm
open MeasureTheory
variable {g : ℕ} {ι L : Type} [AddCommGroup L]

theorem GlobalTheory.GeneratorNorm.frames_eq (P : L →+ (Fin g → ℂ)) (dP : DiscreteTopology P.range) (sP : Submodule.span ℝ (Set.range P) = ⊤)
    (U : ι → (Fin g → ℂ) → Prop) (Uo : ∀ j, IsOpen {z | U j z}) (Uc : ∀ z, ∃ j, U j z)
    (Up : ∀ j z a, U j z → U j (z + P a)) (tr : ι → ι → (Fin g → ℂ) → ℂ) (fr fr' : ι → (Fin g → ℂ) → ℂ)
    (A : L → (Fin g → ℂ) → ℝ)
    (d : ∀ j, DifferentiableOn ℂ (fr j) {z | U j z}) (d' : ∀ j, DifferentiableOn ℂ (fr' j) {z | U j z})
    (n : ∀ j z, U j z → fr j z ≠ 0)
    (c : ∀ j j' z, U j z → U j' z → fr j z = tr j j' z * fr j' z)
    (c' : ∀ j j' z, U j z → U j' z → fr' j z = tr j j' z * fr' j' z)
    (o : ∀ j, U j 0 → fr' j 0 = fr j 0)
    (p : ∀ a j z, U j z → ‖fr j z‖ = A a z * ‖fr j (z + P a)‖)
    (p' : ∀ a j z, U j z → ‖fr' j z‖ = A a z * ‖fr' j (z + P a)‖) (j z) (hz : U j z) : fr' j z = fr j z := by sorry
