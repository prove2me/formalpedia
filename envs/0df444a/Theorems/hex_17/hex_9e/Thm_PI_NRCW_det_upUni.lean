-- Prove2me | Theorems.hex_17.hex_9e.Thm_PI_NRCW_det_upUni
-- name    : PI.NRCW.det_upUni
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:33.920771+00:00
-- url     : https://prove2.me/theorems/179e71a2-9182-533f-ac43-6aba7f05de7d
-- title:
--   NRCW: det up Uni
-- statement:
--   The NRCW construction uses the det up Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L74-L76

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open Formalism.MainNotions.S PI.PairValDefs Matrix
variable {K : Type} [Field K] [NumberField K]

theorem PI.NRCW.det_upUni {N : ℕ} {U : Matrix (Fin N) (Fin N) K} (hU : IsUpUni U) : U.det = 1 := by sorry
