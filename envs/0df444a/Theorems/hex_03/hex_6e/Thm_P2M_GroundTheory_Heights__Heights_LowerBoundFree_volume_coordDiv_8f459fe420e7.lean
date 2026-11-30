-- Prove2me | Theorems.hex_03.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coordDiv_8f459fe420e7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coordDiv_8f459fe420e7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:21.278718+00:00
-- url     : https://prove2.me/theorems/036e3103-59d0-55c8-81b1-2cc37ab4800b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free volume coord Div 8f459fe420e7: P2 M Ground Theory Heights  Heights Lower Bound Free volume coord Div 8f459fe420e7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free volume coord Div 8f459fe420e7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free volume coord Div 8f459fe420e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PDivisorPreimageNull.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PDivisorPreimageNull.lean#L14-L20

import Mathlib
import Definitions.hex_73.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDivisorPreimageNull
import Definitions.hex_db.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsParamImageNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_85.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PDivisorPreimageNull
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Set
open ReciprocityTheory.AnForm.A (coordDiv)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coordDiv_8f459fe420e7 {D : ℕ} (S : Finset (Fin D)) : volume (coordDiv S) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«volume_coordDiv» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coordDiv_8f459fe420e7
