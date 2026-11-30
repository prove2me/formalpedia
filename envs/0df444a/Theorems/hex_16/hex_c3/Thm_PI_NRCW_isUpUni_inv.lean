-- Prove2me | Theorems.hex_16.hex_c3.Thm_PI_NRCW_isUpUni_inv
-- name    : PI.NRCW.isUpUni_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:24:34.848431+00:00
-- url     : https://prove2.me/theorems/16c364a9-6a82-49b8-86be-3eb90eb79d45
-- title:
--   NRCW: is Up Uni inv
-- statement:
--   The NRCW construction uses the is Up Uni inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L78-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L78-L94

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

theorem PI.NRCW.isUpUni_inv {N : ℕ} {U : Matrix (Fin N) (Fin N) K} (hU : IsUpUni U) :
    IsUpUni U⁻¹ ∧ U * U⁻¹ = 1 := by sorry
