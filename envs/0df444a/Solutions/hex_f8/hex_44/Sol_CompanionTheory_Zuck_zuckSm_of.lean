-- Prove2me | solution 1 for CompanionTheory.Zuck.zuckSm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:20.847296+00:00
-- url     : https://prove2.me/submissions/351aed70-d487-46a4-91e3-7277fed0acdb

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_5e.hex_05.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ShiftApply
import Theorems.hex_fd.hex_06.Thm_CompanionTheory_Zuck_decV
import Theorems.hex_34.hex_45.Thm_CompanionTheory_Zuck_decW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam)
open PI.ZuckTensor (GapAtLeast)
variable {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace CompanionTheory.Zuck
theorem _root_.solution (S : Steps) (Lb : Lib t) : ZuckSm t := by
  intro k r ε mu R h hk hR hg
  refine ⟨fun l RI ht hD hI => ?_, fun RI ht hI => ?_⟩
  · exact S.toRaw k r (wedge k r l) (mkU R hR) _ (fun I => mkU (RI I) (hI I))
      (decW S Lb hk l (U := mkU R hR) hR hg (by push_cast at ht ⊢; linarith) hD _ hI)
  · exact S.toRaw k r (vr k r true) (mkU R hR) _ (fun s => mkU (RI s) (hI s))
      (decV S Lb hk true (U := mkU R hR) hR hg (by push_cast at ht ⊢; linarith) _ hI)
end CompanionTheory.Zuck
