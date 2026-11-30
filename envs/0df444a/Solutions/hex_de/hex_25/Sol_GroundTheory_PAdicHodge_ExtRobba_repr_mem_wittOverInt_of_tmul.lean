-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.repr_mem_wittOverInt_of_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:50:18.675861+00:00
-- url     : https://prove2.me/submissions/43e6e976-8ef6-4bea-877c-c749bc05db01

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_37.hex_ec.Thm_GroundTheory_PAdicHodge_ExtRobba_algebraMap_mem_wittOverInt
import Theorems.hex_b5.hex_4f.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaBasis_repr_tmul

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
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hι : ∀ a, ‖ι a‖ ≤ 1) {w : WittOver p ι}
    (hw : w ∈ wittOverInt p ι) (o : normInteger K) (j : Fin (ramIdx p hϖ)) :
    (gammaBasis p ι hϖ).repr (w ⊗ₜ o) j ∈ wittOverInt p ι := by
  rw [gammaBasis_repr_tmul]
  exact mul_mem hw (algebraMap_mem_wittOverInt p ι hι _)
end GroundTheory.PAdicHodge.ExtRobba
