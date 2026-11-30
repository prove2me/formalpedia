-- Prove2me | Theorems.hex_03.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_fs_sq_084295090674
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_fs_sq_084295090674
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:30.349532+00:00
-- url     : https://prove2.me/theorems/0381061a-68f2-5d59-b64c-efe86ea45128
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top fs sq 084295090674: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top fs sq 084295090674
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top fs sq 084295090674 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top fs sq 084295090674 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L62-L64

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_53.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIMultilin
import Definitions.hex_3f.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseTop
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseTop

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_fs_sq_084295090674 {J : Type} [Fintype J] (z : J → ℂ) : (fsMetric J).ρ z ^ 2 = ∑ i, ‖z i‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseTop».«fs_sq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_fs_sq_084295090674
