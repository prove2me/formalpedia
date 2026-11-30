-- Prove2me | Theorems.hex_28.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_isMultiHomog_blockForms_660d77c2ebb0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_isMultiHomog_blockForms_660d77c2ebb0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:02.597335+00:00
-- url     : https://prove2.me/theorems/28293764-18ca-5082-8f0d-ad1e4989ece3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg is Multi Homog block Forms 660d77c2ebb0: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg is Multi Homog block Form
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg is Multi Homog block Forms 660d77c2ebb0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg is Multi Homog block Forms 660d77c2ebb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphDeg.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphDeg.lean#L16-L28

import Mathlib
import Definitions.hex_69.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphDeg
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_91.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsChartRankAdjoin
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphDeg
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_isMultiHomog_blockForms_660d77c2ebb0 {K : Type} [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {κ : Type}
    (k₀ : K) (M : Matrix (Ix κ) (ι k₀) ℤ) (q : Σ k, GlobalTheory κ k) :
    IsMultiHomog (blockForms k₀ M q) (blockDeg k₀ 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphDeg».«isMultiHomog_blockForms» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_isMultiHomog_blockForms_660d77c2ebb0
