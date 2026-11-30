-- Prove2me | Theorems.hex_35.hex_b9.Thm_GlobalTheory_GeneratorNorm_density
-- name    : GlobalTheory.GeneratorNorm.density
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:48:46.087601+00:00
-- url     : https://prove2.me/theorems/35b9a7f5-f2a1-5eb0-912d-574548d88555
-- title:
--   Generator Norm: density
-- statement:
--   The Generator Norm construction uses the density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaL2FamilyUniformCompare.lean#L85-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaL2FamilyUniformCompare.lean#L85-L116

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

theorem GlobalTheory.GeneratorNorm.density (P : L →+ (Fin g → ℂ)) {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (U : ι → (Fin g → ℂ) → Prop) (Uo : ∀ j, IsOpen {z | U j z}) (Uc : ∀ z, ∃ j, U j z)
    (Up : ∀ j z a, U j z → U j (z + P a)) (fr S : ι → (Fin g → ℂ) → ℂ) (θ : (Fin g → ℂ) → ℂ)
    (d : ∀ j, DifferentiableOn ℂ (fr j) {z | U j z}) (dS : ∀ j, DifferentiableOn ℂ (S j) {z | U j z})
    (n : ∀ j z, U j z → fr j z ≠ 0)
    (p : ∀ a j z, U j z → ‖fr j z‖ =
      Real.exp (Real.pi * (hermForm Hm z (P a)).re + Real.pi / 2 * (hermForm Hm (P a) (P a)).re) * ‖fr j (z + P a)‖)
    (Sp : ∀ a j z, S j (z + P a) = S j z) (hθ : ∀ j z, U j z → S j z = θ z * fr j z) :
    Continuous (fun z => ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re)) ∧
      ∀ a z, ‖θ (z + P a)‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm (z + P a) (z + P a)).re) =
        ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re) := by sorry
