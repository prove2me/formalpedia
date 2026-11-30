-- Prove2me | Theorems.hex_02.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_proof_e6670fcd22f9
-- name    : P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_proof_e6670fcd22f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:20.310254+00:00
-- url     : https://prove2.me/theorems/022a28c2-62a6-5031-85e3-dc790d678a37
-- title:
--   P2 M Ground Theory Heights  Heights Complex Fibre Cycle proof e6670fcd22f9: P2 M Ground Theory Heights  Heights Complex Fibre Cycle proof e6670fcd22f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Fibre Cycle proof e6670fcd22f9 construction uses the P2 M Ground Theory Heights  Heights Complex Fibre Cycle proof e6670fcd22f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PComplexFibreCycle.lean#L52-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PComplexFibreCycle.lean#L52-L81

import Mathlib
import Definitions.hex_5c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ComplexFibreIdealBot
import Definitions.hex_de.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Characterised
import Definitions.hex_53.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsIncIdealNeBotDim
import Definitions.hex_fb.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PSpecFirstMemIncIdeal
import Definitions.hex_bb.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_AevalGenericIdealIff
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ComplexChowFormToChowForm_proof_775875bd000c
import Theorems.hex_8a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreIdeal_proof_d302268479b9
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_49.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_SpecFirstMemIncIdeal_proof_7bce0fa7429b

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
open ComplexFibreCycle

theorem P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_proof_e6670fcd22f9 (hBC : ChowFormBaseChange.Statement) (hNe : SpecFirstNe.Statement)
    (hBot : IncIdealNeBotDim.Statement) (hDim : ConeDimOfChowForm.Statement) :
    ComplexFibreCycle.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexFibreCycle».«proof» := P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_proof_e6670fcd22f9
