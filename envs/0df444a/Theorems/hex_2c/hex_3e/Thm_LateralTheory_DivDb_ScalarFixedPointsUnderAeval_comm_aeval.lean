-- Prove2me | Theorems.hex_2c.hex_3e.Thm_LateralTheory_DivDb_ScalarFixedPointsUnderAeval_comm_aeval
-- name    : LateralTheory.DivDb.ScalarFixedPointsUnderAeval.comm_aeval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:52.353561+00:00
-- url     : https://prove2.me/theorems/2c3e9789-842a-5fdd-ba56-9c21419d0c4c
-- title:
--   Scalar Fixed Points Under Aeval: comm aeval
-- statement:
--   The Scalar Fixed Points Under Aeval construction uses the comm aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FixScalOf.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FixScalOf.lean#L10-L16

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalEig
import Definitions.hex_7f.hex_7e.Def_Development_EtaleCohomology_DivisorCycles_FixScalOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ScalarFixedPointsUnderAeval
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.ScalarFixedPointsUnderAeval.comm_aeval (y p : Mat C N) (h : Commute y p) (Q : C[X]) : Commute (aeval y Q) p := by sorry
