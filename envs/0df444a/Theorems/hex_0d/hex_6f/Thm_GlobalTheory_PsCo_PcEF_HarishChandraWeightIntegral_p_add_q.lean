-- Prove2me | Theorems.hex_0d.hex_6f.Thm_GlobalTheory_PsCo_PcEF_HarishChandraWeightIntegral_p_add_q
-- name    : GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral.p_add_q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:52.330935+00:00
-- url     : https://prove2.me/theorems/0d6fc1a6-c501-5dcb-8d7a-81ebbd01b862
-- title:
--   Harish Chandra Weight Integral: p add q
-- statement:
--   The Harish Chandra Weight Integral construction uses the p add q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L43-L46

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_31.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraWeightIntegralDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral.p_add_q (ε : Fin n → Bool) : pOf ε + qOf ε = n := by sorry
