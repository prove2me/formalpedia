-- Prove2me | solution 2 for Formalism.L2.Th1.B.Map.map_lU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:43.262867+00:00
-- url     : https://prove2.me/submissions/6f4c2639-712f-4d2c-850a-2e54bc1f96e4

import Mathlib
import Definitions.hex_10.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_OneAddMulDerivLogSubst
import Definitions.hex_80.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementC
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Map
open Formalism.InvariantFactorPaths.G7 (at1 cob)
variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K')
theorem solution (l : PowerSeries K) :
    PowerSeries.map j (lU l) = lU (PowerSeries.map j l) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
