-- Prove2me | Theorems.hex_28.hex_d9.Thm_Formalism_MainNotions_LeviCoordinates_projection_count_cusp_of_finite_volume
-- name    : Formalism.MainNotions.LeviCoordinates.projection_count_cusp_of_finite_volume
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:54.627738+00:00
-- url     : https://prove2.me/theorems/28d9d485-b933-580b-a4e5-7e0665214cd1
-- title:
--   Levi Coordinates: projection count cusp of finite volume
-- statement:
--   The Levi Coordinates construction uses the projection count cusp of finite volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/UnitaryRepUnimodularOfFiniteVolume.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/UnitaryRepUnimodularOfFiniteVolume.lean#L43-L47

import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.projection_count_cusp_of_finite_volume {n₀ : ℕ} {A C : ℝ}
    (hred : ∀ X : CData, X.HypB n₀ A → X.GapAboveThreeHalvesPower → X.GapAboveSquareRootThreshold C → RepA X → UnimodF X → X.ProjStep ∧ X.CountedStep ∧ X.CuspStep)
    (hV : ∀ X : CData, X.HypB n₀ A → X.FinVol) : StepsB n₀ A C := by sorry
