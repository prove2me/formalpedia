-- Prove2me | Theorems.hex_05.hex_98.Thm_GlobalTheory_PsCo_PcEF_compactDiscreteSeries_ownType
-- name    : GlobalTheory.PsCo.PcEF.compactDiscreteSeries_ownType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:46.261509+00:00
-- url     : https://prove2.me/theorems/05984eaf-8465-51d2-a4b9-9501cd483ec8
-- title:
--   Pc EF: compact Discrete Series own Type
-- statement:
--   The Pc EF construction uses the compact Discrete Series own Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L49-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L49-L109

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_41.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactDiscreteSeriesOwnType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.compactDiscreteSeries_ownType : CptCase := by sorry
