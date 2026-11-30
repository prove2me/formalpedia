-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralSection_noCommonZero_iff_c4663b472905
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:59:22.968055+00:00
-- url     : https://prove2.me/submissions/d18786fd-bd98-44e7-ba32-6477710d7783

import Mathlib
import Definitions.hex_7e.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Statements
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_7f.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_Height
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_20.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_NoCommonZeroComplex
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Theorems.hex_52.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_IntegralSection_nonzeroAt_of_noCommonZero_5dd630099693
import Theorems.hex_69.hex_50.Thm_P2M_GroundTheory_Heights__Heights_IntegralSection_noCommonZero_of_nonzeroAt_169afa7037c4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights
namespace IntegralSection
theorem _root_.solution (hS : NoCommonZeroComplex.Statement)
    {P : ArithVariety n} {a : ι → ℤ} {J : ℕ} (s : Fin J → IntegralSection P a)
    {Ω : Type*} [Field Ω] {y : Coord n → Ω} (hy : Geo.mCoordIdeal (ι := blockIdx n) y = P.ideal) :
    IndefiniteRowSideFullHecke.HeightsSet.NoCommonZero (ι := blockIdx n) P.ideal y a (fun j ↦ (s j).valueAt y) ↔
      ∀ x ∈ P.points (AlgebraicClosure ℚ), ∃ j, (s j).NonzeroAt x :=
  ⟨IntegralSection.nonzeroAt_of_noCommonZero s hy algClosureEmbedding,
    IntegralSection.noCommonZero_of_nonzeroAt hS s hy⟩
end IntegralSection
end GroundTheory.Heights₂.Heights
