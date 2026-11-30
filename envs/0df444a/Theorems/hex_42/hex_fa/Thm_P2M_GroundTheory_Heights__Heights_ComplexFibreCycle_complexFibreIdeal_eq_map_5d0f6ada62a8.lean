-- Prove2me | Theorems.hex_42.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_complexFibreIdeal_eq_map_5d0f6ada62a8
-- name    : P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_complexFibreIdeal_eq_map_5d0f6ada62a8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:55:13.046836+00:00
-- url     : https://prove2.me/theorems/42fa3b5a-a002-5ec6-b5c1-d2f11c0f1a24
-- title:
--   P2 M Ground Theory Heights  Heights Complex Fibre Cycle complex Fibre Ideal eq map 5d0f6ada62a8: P2 M Ground Theory Heights  Heights Complex Fibre Cycle complex Fibre Ideal eq map 5d0f6ada62a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Fibre Cycle complex Fibre Ideal eq map 5d0f6ada62a8 construction uses the P2 M Ground Theory Heights  Heights Complex Fibre Cycle complex Fibre Ideal eq map 5d0f6ada62a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PComplexFibreCycle.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PComplexFibreCycle.lean#L19-L26

import Mathlib
import Definitions.hex_5c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ComplexFibreIdealBot
import Definitions.hex_de.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Characterised
import Definitions.hex_53.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsIncIdealNeBotDim
import Definitions.hex_fb.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PSpecFirstMemIncIdeal
import Definitions.hex_bb.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_AevalGenericIdealIff
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ComplexFibreCycle

theorem P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_complexFibreIdeal_eq_map_5d0f6ada62a8 {n : ℕ} (P : Ideal (MRing (PBlk n))) :
    complexFibreIdeal P = (ObjectsChow.genericIdeal P).map (MvPolynomial.map (Rat.castHom ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexFibreCycle».«complexFibreIdeal_eq_map» := P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_complexFibreIdeal_eq_map_5d0f6ada62a8
