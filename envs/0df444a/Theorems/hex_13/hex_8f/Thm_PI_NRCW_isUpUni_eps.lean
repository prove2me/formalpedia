-- Prove2me | Theorems.hex_13.hex_8f.Thm_PI_NRCW_isUpUni_eps
-- name    : PI.NRCW.isUpUni_eps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:32.363422+00:00
-- url     : https://prove2.me/theorems/138fe501-d4d7-531c-85a3-559bee1b322b
-- title:
--   NRCW: is Up Uni eps
-- statement:
--   The NRCW construction uses the is Up Uni eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L132-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L132-L140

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
variable [StarRing K]

theorem PI.NRCW.isUpUni_eps {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (hM : IsUpUni M) :
    IsUpUni (epsM r * M * epsM r) := by sorry
