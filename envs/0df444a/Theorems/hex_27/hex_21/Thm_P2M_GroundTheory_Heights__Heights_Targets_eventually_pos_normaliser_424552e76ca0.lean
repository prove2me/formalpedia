-- Prove2me | Theorems.hex_27.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Targets_eventually_pos_normaliser_424552e76ca0
-- name    : P2M_GroundTheory_Heights__Heights_Targets_eventually_pos_normaliser_424552e76ca0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:28.406509+00:00
-- url     : https://prove2.me/theorems/27218f77-b51b-5444-a45e-356eb3c796c6
-- title:
--   P2 M Ground Theory Heights  Heights Targets eventually pos normaliser 424552e76ca0: P2 M Ground Theory Heights  Heights Targets eventually pos normaliser 424552e76ca0
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets eventually pos normaliser 424552e76ca0 construction uses the P2 M Ground Theory Heights  Heights Targets eventually pos normaliser 424552e76ca0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MoriwakiHS.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MoriwakiHS.lean#L27-L31

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
import Definitions.hex_5e.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Targets_eventually_pos_normaliser_424552e76ca0 (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«eventually_pos_normaliser» := P2M_GroundTheory_Heights__Heights_Targets_eventually_pos_normaliser_424552e76ca0
