-- Prove2me | Theorems.hex_34.hex_52.Thm_PI_AprimeInfW_BJ_orth_sum
-- name    : PI.AprimeInfW.BJ_orth_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:29.069743+00:00
-- url     : https://prove2.me/theorems/3452f57d-9ae9-513b-b06d-2ee326d7dcbf
-- title:
--   Aprime Inf W: BJ orth sum
-- statement:
--   The Aprime Inf W construction uses the BJ orth sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExistsOrthonormalPerp.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExistsOrthonormalPerp.lean#L179-L181

import Mathlib
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Definitions.hex_41.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PerpPosV
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_2e.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianDiagonalization_ExistsOrthogonalFamily
import Definitions.hex_27.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExistsOrthonormalPerp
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
open Matrix Finset
variable {n : ℕ} (ε : Fin n → Bool)

theorem PI.AprimeInfW.BJ_orth_sum {k : ℕ} (u : Fin k → Fin n → ℂ) (huo : ∀ i j, BJ ε (u i) (u j) = if i = j then 1 else 0)
    (c : Fin k → ℂ) (j : Fin k) : BJ ε (u j) (∑ l, c l • u l) = c j := by sorry
