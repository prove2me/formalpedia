-- Prove2me | Theorems.hex_2c.hex_40.Thm_PI_AprimeInfW_rs_mp
-- name    : PI.AprimeInfW.rs_mp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:41.271885+00:00
-- url     : https://prove2.me/theorems/2c40cd75-8eac-55c9-b535-8c0f5011f8dc
-- title:
--   Aprime Inf W: rs mp
-- statement:
--   The Aprime Inf W construction uses the rs mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PjRows.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PjRows.lean#L46-L62

import Mathlib
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
import Definitions.hex_7f.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
variable {n k m : ℕ} (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S}) (eU : Fin m ≃ {i // i ∉ S})

theorem PI.AprimeInfW.rs_mp : MeasurePreserving (rsL S eS eU) volume volume := by sorry
