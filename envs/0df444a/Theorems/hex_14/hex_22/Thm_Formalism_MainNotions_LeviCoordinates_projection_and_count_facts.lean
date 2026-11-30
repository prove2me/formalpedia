-- Prove2me | Theorems.hex_14.hex_22.Thm_Formalism_MainNotions_LeviCoordinates_projection_and_count_facts
-- name    : Formalism.MainNotions.LeviCoordinates.projection_and_count_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:46.649816+00:00
-- url     : https://prove2.me/theorems/142297dd-3fb8-50e9-85f4-189699012b9d
-- title:
--   Levi Coordinates: projection and count facts
-- statement:
--   The Levi Coordinates construction uses the projection and count facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OperatorExistsOfUnitaryContinuous.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OperatorExistsOfUnitaryContinuous.lean#L20-L23

import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Definitions.hex_f3.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjDensUpper
import Definitions.hex_d4.hex_39.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OperatorExistsOfUnitaryContinuous
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.projection_and_count_facts (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (hph : Integrable (phOf X.I X.σ X.w) (muInf X)) (hR : RepA X) (hUm : UnimodF X) :
    X.ProjStep ∧ X.CountedStep := by sorry
