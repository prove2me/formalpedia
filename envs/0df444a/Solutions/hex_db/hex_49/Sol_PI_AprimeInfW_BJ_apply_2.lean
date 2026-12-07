-- Prove2me | solution 2 for PI.AprimeInfW.BJ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:47.187933+00:00
-- url     : https://prove2.me/submissions/ce333bec-2268-4a61-a3a7-1559afeed827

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
theorem solution (x y : Fin n → ℂ) : BJ ε x y = star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) := by 
  rfl
