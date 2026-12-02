-- Prove2me | solution 1 for PI.IwaMeasEx.KV.ofReal_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:14:25.951073+00:00
-- url     : https://prove2.me/submissions/e7f03846-7b48-4867-9df9-13dbaf619bd8

import Definitions.hex_2e.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicFundamentalDomain
import Definitions.hex_e7.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_IwasawaVolumeBoundOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.KV
open MeasureTheory
open scoped ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
  Formalism.L2.S.S7.PositiveOrthantChangeOfVariables
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
open PI.IwaMeasEx.Sk
namespace PI.IwaMeasEx.KV
theorem _root_.solution (a b : ℝ) : ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal (a * b) := by
  by_cases ha : 0 ≤ a
  · rw [ENNReal.ofReal_mul ha]
  · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.mp ha)), zero_mul]
    exact zero_le
end PI.IwaMeasEx.KV
