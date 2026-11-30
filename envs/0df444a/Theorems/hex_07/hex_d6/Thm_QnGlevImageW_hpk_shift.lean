-- Prove2me | Theorems.hex_07.hex_d6.Thm_QnGlevImageW_hpk_shift
-- name    : QnGlevImageW.hpk_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:41.817443+00:00
-- url     : https://prove2.me/theorems/07d61c49-501b-5e32-a049-9a93e8200f02
-- title:
--   Qn Glev Image W: hpk shift
-- statement:
--   The Qn Glev Image W construction uses the hpk shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L42-L48

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open QnGlevImageW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q

theorem QnGlevImageW.hpk_shift (k i r' : ℕ) (s t : Fin (2 * r' + k + 1)) :
    Hpk k (i + r') (levPos k i r' s) (levPos k i r' t) = Hpk k r' s t := by sorry
