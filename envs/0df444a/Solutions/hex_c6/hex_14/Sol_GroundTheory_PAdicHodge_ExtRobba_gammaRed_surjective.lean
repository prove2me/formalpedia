-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaRed_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:58:39.260028+00:00
-- url     : https://prove2.me/submissions/9cbbac18-e366-4855-8327-8aa881fc9a3f

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution : Function.Surjective (gammaRed p ι) := by
  intro a
  refine ⟨(WittOver.equiv p ι).symm (teichmuller p a) ⊗ₜ 1, ?_⟩
  rw [gammaRed_tmul, map_one, map_one, mul_one]
  exact teichmuller_coeff_zero p a
end GroundTheory.PAdicHodge.ExtRobba
