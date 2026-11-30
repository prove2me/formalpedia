-- Prove2me | Theorems.hex_08.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBigO_natCast_add_one_c53fc2c5fdd4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBigO_natCast_add_one_c53fc2c5fdd4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:52.347321+00:00
-- url     : https://prove2.me/theorems/08f2d0c2-c5fc-5500-a473-bd7f4bae6f69
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Big O nat Cast add one c53fc2c5fdd4: P2 M Ground Theory Heights  Heights Hilbert Samuel is Big O nat Cast add one c53fc2c5fdd4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Big O nat Cast add one c53fc2c5fdd4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Big O nat Cast add one c53fc2c5fdd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L97-L103

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBigO_natCast_add_one_c53fc2c5fdd4 :
    (fun n : ℕ => (n : ℝ) + 1) =O[atTop] fun n : ℕ => (n : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isBigO_natCast_add_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBigO_natCast_add_one_c53fc2c5fdd4
