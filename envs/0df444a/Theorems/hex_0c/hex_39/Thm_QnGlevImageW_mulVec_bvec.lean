-- Prove2me | Theorems.hex_0c.hex_39.Thm_QnGlevImageW_mulVec_bvec
-- name    : QnGlevImageW.mulVec_bvec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:56.721081+00:00
-- url     : https://prove2.me/theorems/0c39e440-c219-4e0e-a944-ccb6d3a2c9e0
-- title:
--   Qn Glev Image W: mul Vec bvec
-- statement:
--   The Qn Glev Image W construction uses the mul Vec bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L15-L18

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

theorem QnGlevImageW.mulVec_bvec {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (q : Fin m) :
    g *ᵥ bvec q = fun p => g p q := by sorry
