-- Prove2me | solution 1 for GlobalTheory.CM.Compare.isThetaDeg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:12:38.721481+00:00
-- url     : https://prove2.me/submissions/9e69e623-c1b4-4f44-aa7a-75d9120e742e

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Theorems.hex_6d.hex_6a.Thm_GlobalTheory_LamF_KeyArch_pos_of_isArchNorm
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Compare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CM.Compare
theorem _root_.solution (x : KeyIn K) (δ : ℝ) : IsThetaDeg x δ ↔ LogarithmicDifferentialCharacter.IsDegDe x δ := by
  refine exists₂_congr fun oa nth => ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, fun σ => ⟨?_, b σ⟩, d⟩,
    fun ⟨a, c, b, d⟩ => ⟨a, fun σ => (b σ).2, c, d⟩⟩
  obtain ⟨x', nη, -, h⟩ := b σ
  exact (LamF.KeyArch.pos_of_isArchNorm thetaUnifAV_all x' h).1
end GlobalTheory.CM.Compare
