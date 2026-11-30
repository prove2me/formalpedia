-- Prove2me | Theorems.hex_43.hex_aa.Thm_PI_IsoDerivBFintype_le_of_oe
-- name    : PI.IsoDerivBFintype.le_of_oe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:08:16.358369+00:00
-- url     : https://prove2.me/theorems/43aa3822-15a2-4e36-98d0-d9e30051654a
-- title:
--   Iso Deriv BFintype: le of oe
-- statement:
--   The Iso Deriv BFintype construction uses the le of oe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IsometryDerivative/ApplyAt0EqSum.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IsometryDerivative/ApplyAt0EqSum.lean#L13-L14

import Mathlib
import Definitions.hex_79.hex_ac.Def_Formalism_PeriodIntegrals_IsoDerivB
import Definitions.hex_51.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ExistsOePerm
import Definitions.hex_fd.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ApplyAt0EqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.IsoDerivBFintype
open PI.IsoDerivB

theorem PI.IsoDerivBFintype.le_of_oe {h n : ℕ} (J : Fin h ↪o Fin n) : h ≤ n := by sorry
