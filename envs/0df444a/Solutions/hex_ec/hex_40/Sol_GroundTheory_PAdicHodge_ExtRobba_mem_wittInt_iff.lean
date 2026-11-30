-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.mem_wittInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:31:21.033569+00:00
-- url     : https://prove2.me/submissions/28035408-3313-438a-8a68-d7a67eef1a9d

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution {w : WittVector p L} : w ∈ wittInt p ↔ ∀ n, ‖w.coeff n‖ ≤ 1 := by
  constructor
  · rintro ⟨v, rfl⟩ n
    rw [WittVector.map_coeff]
    exact mem_normInteger.1 (v.coeff n).2
  · intro h
    refine ⟨WittVector.mk p fun n => ⟨w.coeff n, mem_normInteger.2 (h n)⟩, ?_⟩
    ext n
    simp [WittVector.map_coeff]
end GroundTheory.PAdicHodge.ExtRobba
