-- Prove2me | Theorems.hex_19.hex_f6.Thm_QnGlevImageW_levPos_mem
-- name    : QnGlevImageW.levPos_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:22:21.954581+00:00
-- url     : https://prove2.me/theorems/19f6dd5c-af73-41eb-a4e5-1f1010254966
-- title:
--   Qn Glev Image W: lev Pos mem
-- statement:
--   The Qn Glev Image W construction uses the lev Pos mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L20-L24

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

theorem QnGlevImageW.levPos_mem (k i r' : ℕ) (x : Fin (2 * r' + k + 1)) :
    i ≤ (levPos k i r' x).val ∧ (levPos k i r' x).val < 2 * r' + k + 1 + i := by sorry
