-- Prove2me | Theorems.hex_1f.hex_95.Thm_PI_NMeasInv_UnitaryGroupMassFormula_Pw_sum
-- name    : PI.NMeasInv.UnitaryGroupMassFormula.Pw_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:21:10.820321+00:00
-- url     : https://prove2.me/theorems/1f955205-d555-5ddb-a1cf-b21b8ca183a9
-- title:
--   Unitary Group Mass Formula: Pw sum
-- statement:
--   The Unitary Group Mass Formula construction uses the Pw sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MeasureInverseContraction/ConjSubMulVec.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MeasureInverseContraction/ConjSubMulVec.lean#L26-L31

import Mathlib
import Definitions.hex_d4.hex_df.Def_Formalism_PeriodIntegrals_NMeasInv
import Definitions.hex_2c.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_AmatInvMul
import Definitions.hex_70.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_ConjSubMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.NMeasInv PI.NMeasInv.UnitaryGroupMassFormula
variable {n r : ℕ} {ε : Fin n → Bool} {e f : Fin r → Fin n → ℂ}

theorem PI.NMeasInv.UnitaryGroupMassFormula.Pw_sum {ι : Type*} (s : Finset ι) (x : ι → Fin n → ℂ) :
    Pw ε e f (∑ i ∈ s, x i) = ∑ i ∈ s, Pw ε e f (x i) := by sorry
