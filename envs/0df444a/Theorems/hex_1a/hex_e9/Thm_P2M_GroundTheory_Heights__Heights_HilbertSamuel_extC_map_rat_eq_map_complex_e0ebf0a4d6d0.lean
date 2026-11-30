-- Prove2me | Theorems.hex_1a.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_extC_map_rat_eq_map_complex_e0ebf0a4d6d0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_extC_map_rat_eq_map_complex_e0ebf0a4d6d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:56:41.386548+00:00
-- url     : https://prove2.me/theorems/1ae9e3d7-37fe-5215-b569-e0a0bcad9de8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ext C map rat eq map complex e0ebf0a4d6d0: P2 M Ground Theory Heights  Heights Hilbert Samuel ext C map rat eq map complex e0ebf0a4d6d0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ext C map rat eq map complex e0ebf0a4d6d0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ext C map rat eq map complex e0ebf0a4d6d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentDegree.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentDegree.lean#L16-L23

import Mathlib
import Definitions.hex_65.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentDegree
import Definitions.hex_56.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResInt
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_ea.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_extC_map_rat_eq_map_complex_e0ebf0a4d6d0 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι)) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.extC (P.map (MvPolynomial.map (Int.castRingHom ℚ))) =
      P.map (MvPolynomial.map (Int.castRingHom ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«extC_map_rat_eq_map_complex» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_extC_map_rat_eq_map_complex_e0ebf0a4d6d0
