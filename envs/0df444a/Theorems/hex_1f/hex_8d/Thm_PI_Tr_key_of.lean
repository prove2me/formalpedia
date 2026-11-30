-- Prove2me | Theorems.hex_1f.hex_8d.Thm_PI_Tr_key_of
-- name    : PI.Tr.key_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T18:11:04.727954+00:00
-- url     : https://prove2.me/theorems/1f8d5f1e-9017-4789-8e3b-7ef589879e8d
-- title:
--   Tr: key of
-- statement:
--   The Tr construction uses the key of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeTransference/Skeleton.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeTransference/Skeleton.lean#L11-L15

import Mathlib
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_b2.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_TransferenceKey
import Definitions.hex_63.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_DualTransport
import Definitions.hex_9b.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Minima
import Definitions.hex_da.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Skeleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open PI PI.Tr

theorem PI.Tr.key_of (hL : KeyLarge) (hS : KeySmall) : PI.TransferenceKey := by sorry
