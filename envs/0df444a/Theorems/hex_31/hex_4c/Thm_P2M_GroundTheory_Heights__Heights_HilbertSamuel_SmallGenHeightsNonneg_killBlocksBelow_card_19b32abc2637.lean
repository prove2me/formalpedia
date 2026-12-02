-- Prove2me | Theorems.hex_31.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_card_19b32abc2637
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_card_19b32abc2637
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:15:34.14058+00:00
-- url     : https://prove2.me/theorems/314c1af3-1c79-5961-a4c4-de1c62f9452e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg kill Blocks Below card 19b32abc2637: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg kill Blocks
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg kill Blocks Below card 19b32abc2637 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg kill Blocks Below card 19b32abc2637 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L86-L93

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_card_19b32abc2637 (f : MRing ι) :
    killBlocksBelow (Fintype.card K) f = C (constantCoeff f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenHeightsNonneg».«killBlocksBelow_card» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_card_19b32abc2637
