-- Prove2me | Theorems.hex_2e.hex_2a.Thm_GlobalTheory_SubIdxCount_one_sub_mul_geom
-- name    : GlobalTheory.SubIdxCount.one_sub_mul_geom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:15:01.228989+00:00
-- url     : https://prove2.me/theorems/2e2a4e0a-5fe2-5513-8f48-cf8184bc8465
-- title:
--   Sub Idx Count: one sub mul geom
-- statement:
--   The Sub Idx Count construction uses the one sub mul geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L48-L57

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_f8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentityStatement
import Definitions.hex_d3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementarySublatticesOfIndexDegreesQBinomialStatement
import Definitions.hex_f7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatHecke
open GlobalTheory GlobalTheory.SubIdxCount

theorem GlobalTheory.SubIdxCount.one_sub_mul_geom (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun n => c ^ n) = 1 := by sorry
