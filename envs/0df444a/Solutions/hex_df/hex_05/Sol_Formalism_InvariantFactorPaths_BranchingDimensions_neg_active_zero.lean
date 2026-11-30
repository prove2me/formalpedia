-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.BranchingDimensions.neg_active_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T09:43:46.271127+00:00
-- url     : https://prove2.me/submissions/1faac413-502d-4eff-b6b9-fb0139c4469b

import Definitions.hex_2f.hex_c2.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementT
import Definitions.hex_6e.hex_85.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_N0LeNs
import Theorems.hex_7e.hex_fb.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_tailNeg_eq
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_ed.hex_30.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_wsize_rev
import Theorems.hex_10.hex_41.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_tailPos_zero
import Theorems.hex_d9.hex_67.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_n0_le_Ns
import Theorems.hex_7b.hex_66.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_stage_le
import Theorems.hex_19.hex_c7.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_stLen_le
import Theorems.hex_a0.hex_d1.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_latestC_succ
import Theorems.hex_53.hex_da.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_actC_true

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.BranchingDimensions
open Letters
variable {D : Letters} {mu : D.Stages}
namespace Formalism.InvariantFactorPaths.BranchingDimensions
theorem _root_.solution (hP : D.IsPATH mu) (i : ℕ) (ha : actC D (i + 1) = true) :
    tailNeg (D.stLen (i + 1)) (stage mu (i + 1)) 0 - tailNeg (D.stLen i) (stage mu i) 0 ≤
      (D.SNeg 0 (i + 1) : ℤ) - D.SNeg 0 i := by
  obtain ⟨hi, hv⟩ := actC_true.1 ha
  have hS := hP.2.2.2.1 (i + 1) (by omega) (hi.trans (n0_le_Ns D)) hv
  have hW := hP.2.2.2.2.2.1 (i + 1) (by omega) hi hv
  simp only [Nat.add_sub_cancel] at hS hW
  rw [stLen_le _ hi, stLen_le _ (by omega), stage_le _ hi, stage_le _ (by omega), tailNeg_eq, tailNeg_eq]
  unfold Letters.SNeg
  rw [latestC_succ i hi, if_pos (by simp [hv]), List.drop_zero, List.drop_zero, List.sum_cons]
  have h1 := hS.rev.tailPos_zero
  rw [wsize_rev, wsize_rev] at h1
  push_cast
  linarith
end Formalism.InvariantFactorPaths.BranchingDimensions
