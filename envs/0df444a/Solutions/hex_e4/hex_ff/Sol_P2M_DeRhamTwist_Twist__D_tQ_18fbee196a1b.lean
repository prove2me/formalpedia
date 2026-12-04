-- Prove2me | solution 1 for P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:06:54.30095+00:00
-- url     : https://prove2.me/submissions/e2736973-397d-4695-a9f3-f8aa447464d3

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
import Theorems.hex_d7.hex_f3.Thm_DeRhamTwist_Twist_tQ_eq
import Theorems.hex_76.hex_08.Thm_GroundTheory_PAdicHodge_gal_smul_tBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DeRhamTwist DeRhamTwist.Twist
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst
variable {l : ℕ} [Fact l.Prime]
namespace DeRhamTwist.Twist
theorem _root_.solution (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) :
    σD g (tQ l) = qQ l ((chi0 l g : ℤ_[l]) : ℚ_[l]) * tQ l := by
  rw [tQ_eq]
  show galBdRField (toBot g) _ = _
  rw [galBdRField_algebraMap, gal_smul_tBdR, map_mul]
  rfl
end DeRhamTwist.Twist
