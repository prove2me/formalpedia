-- Prove2me | Theorems.hex_45.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_graphMap_xc_90fc6076044b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_graphMap_xc_90fc6076044b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:09.062286+00:00
-- url     : https://prove2.me/theorems/4586a712-c16d-5ca0-ab79-8104291d33fa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg graph Map xc 90fc6076044b: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg graph Map xc 90fc6076044b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg graph Map xc 90fc6076044b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg graph Map xc 90fc6076044b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGraphDeg.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGraphDeg.lean#L40-L43

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_63.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGraphDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGraphDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_graphMap_xc_90fc6076044b {D : ℕ} (i : Fin (D + 1)) :
    graphMap (⊥ : Ideal (MRing (GlobalTheory (Fin (D + 1))))) (Veronese.forms D) (X (xc i)) =
      C (Ideal.Quotient.mk ⊥ (X ⟨(), i⟩)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGraphDeg».«graphMap_xc» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_graphMap_xc_90fc6076044b
