-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.map_mulVec_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:12.994989+00:00
-- url     : https://prove2.me/submissions/7223fb29-8f8d-426f-b12b-23f739f2662d

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_bd.hex_37.Thm_GlobalTheory_LatticePairSum_incl_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
variable {O K}
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (A : Matrix (Fin r) (Fin r) O) (x : Fin r → O) :
    (A.map (algebraMap O K)).mulVec (incl O K r x) = incl O K r (A.mulVec x) := by
  funext i
  rw [incl_apply]
  exact (RingHom.map_mulVec (algebraMap O K) A x i).symm
end GlobalTheory.LatticePairSum
