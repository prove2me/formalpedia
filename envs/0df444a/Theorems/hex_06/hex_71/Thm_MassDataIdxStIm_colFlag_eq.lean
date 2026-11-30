-- Prove2me | Theorems.hex_06.hex_71.Thm_MassDataIdxStIm_colFlag_eq
-- name    : MassDataIdxStIm.colFlag_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:52:06.088904+00:00
-- url     : https://prove2.me/theorems/06711fb5-ae9d-5fb7-9427-35e306c4e47e
-- title:
--   Mass Data Idx St Im: col Flag eq
-- statement:
--   The Mass Data Idx St Im construction uses the col Flag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlagC.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlagC.lean#L65-L66

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_f0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC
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
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
variable {r k : ℕ}

theorem MassDataIdxStIm.colFlag_eq (M : Matrix (Idx r k) (Idx r k) K) :
    ColFlag M ↔ FlagC M (fun b => Pi.single (pe (k := k) b) (1 : K)) := by sorry
