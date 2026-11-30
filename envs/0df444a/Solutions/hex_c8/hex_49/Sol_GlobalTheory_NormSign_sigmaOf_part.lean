-- Prove2me | solution 1 for GlobalTheory.NormSign.sigmaOf_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:30:37.819882+00:00
-- url     : https://prove2.me/submissions/5809883a-2318-4392-98aa-9e6d1cec580a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
import Theorems.hex_34.hex_8f.Thm_P2M_GlobalTheory_NormSign_sigmaOf_mul__ebe98962f7d7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign
namespace GlobalTheory.NormSign
theorem _root_.solution {R : Ranks} (H : Host R) (t : H.E) (g : R.GG) (u : G0) :
    H.sigmaOf g (part H t u) = part H t (g.1 * u) := by
  unfold part
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft g.2) _ _ fun h => ?_
  rw [← sigmaOf_mul']
  rfl
end GlobalTheory.NormSign
