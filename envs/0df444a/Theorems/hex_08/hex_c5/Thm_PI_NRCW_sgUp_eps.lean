-- Prove2me | Theorems.hex_08.hex_c5.Thm_PI_NRCW_sgUp_eps
-- name    : PI.NRCW.sgUp_eps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:34.708935+00:00
-- url     : https://prove2.me/theorems/08c5cff5-e01d-59f3-9a01-9b8dafefbd6c
-- title:
--   NRCW: sg Up eps
-- statement:
--   The NRCW construction uses the sg Up eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L142-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L142-L155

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

theorem PI.NRCW.sgUp_eps {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    sgUp (epsM r * M * epsM r) = - sgUp M := by sorry
