-- Prove2me | Theorems.hex_23.hex_00.Thm_P2M_GroundTheory_Heights__Heights_orbitIdeal_curve_of_mem_points_f73930c82716
-- name    : P2M_GroundTheory_Heights__Heights_orbitIdeal_curve_of_mem_points_f73930c82716
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T13:42:12.148565+00:00
-- url     : https://prove2.me/theorems/2300fffc-2623-5bae-a1d5-196420ea3cea
-- title:
--   P2 M Ground Theory Heights  Heights orbit Ideal curve of mem points f73930c82716: P2 M Ground Theory Heights  Heights orbit Ideal curve of mem points f73930c82716
-- statement:
--   The P2 M Ground Theory Heights  Heights orbit Ideal curve of mem points f73930c82716 construction uses the P2 M Ground Theory Heights  Heights orbit Ideal curve of mem points f73930c82716 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/MemMCoordIdealIffOfIsWeightedHomogeneous.lean#L542-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/MemMCoordIdealIffOfIsWeightedHomogeneous.lean#L542-L546

import Mathlib
import Definitions.hex_7e.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Statements
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_7f.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_Height
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_20.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_NoCommonZeroComplex
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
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

theorem P2M_GroundTheory_Heights__Heights_orbitIdeal_curve_of_mem_points_f73930c82716 [Nonempty ι] (h₁ : OrbitCurve.Statement)
    (P : ArithVariety n) {x : Cone n (AlgebraicClosure ℚ)}
    (hx : x ∈ P.points (AlgebraicClosure ℚ)) :
    Geo.IsArithVar (ι := blockIdx n) (orbitIdeal x) 1 ∧ P.ideal ≤ orbitIdeal x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«orbitIdeal_curve_of_mem_points» := P2M_GroundTheory_Heights__Heights_orbitIdeal_curve_of_mem_points_f73930c82716
