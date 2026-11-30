-- Prove2me | Theorems.hex_45.hex_4e.Thm_MassDataIdxStIm_pf_last
-- name    : MassDataIdxStIm.pf_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:05.188463+00:00
-- url     : https://prove2.me/theorems/454e0547-869f-5fc7-bf49-66294cb202ac
-- title:
--   Mass Data Idx St Im: pf last
-- statement:
--   The Mass Data Idx St Im construction uses the pf last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/RowFlagIff.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/RowFlagIff.lean#L42-L44

import Definitions.hex_86.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSpanSingle
import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {K : Type} [Field K] {r k : ℕ}

theorem MassDataIdxStIm.pf_last : pf (r := r) (k := k) (Fin.last r) = zI := by sorry
