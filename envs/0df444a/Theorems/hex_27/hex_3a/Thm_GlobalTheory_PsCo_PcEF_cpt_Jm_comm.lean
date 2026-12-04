-- Prove2me | Theorems.hex_27.hex_3a.Thm_GlobalTheory_PsCo_PcEF_cpt_Jm_comm
-- name    : GlobalTheory.PsCo.PcEF.cpt_Jm_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:50.654675+00:00
-- url     : https://prove2.me/theorems/273a0a6a-38d7-5f52-a984-a407011624d1
-- title:
--   Pc EF: cpt Jm comm
-- statement:
--   The Pc EF construction uses the cpt Jm comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L26-L30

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

theorem GlobalTheory.PsCo.PcEF.cpt_Jm_comm {ε : Fin n → Bool} (hc : ∀ a b, ε a = ε b) (M : Matrix (Fin n) (Fin n) ℂ) :
    Formalism.REAL.Jm ε * M = M * Formalism.REAL.Jm ε := by sorry
