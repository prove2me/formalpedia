-- Prove2me | Theorems.hex_0d.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_a_34e99c1447db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_a_34e99c1447db
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:23:00.613299+00:00
-- url     : https://prove2.me/theorems/0dd571e7-d455-50e5-8054-e888a5aeae79
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH a 34e99c1447db: P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH a 34e99c1447db
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH a 34e99c1447db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH a 34e99c1447db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsScaledFSTopPos.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsScaledFSTopPos.lean#L18-L21

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
import Definitions.hex_5d.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSTopPos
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_a_34e99c1447db {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] :
    (scaledFSH ι).a = fun _ => 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«scaledFSH_a» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_a_34e99c1447db
