-- Prove2me | solution 1 for ThreeSum.LocalMaskHashes.rightCode_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:56:07.016517+00:00
-- url     : https://prove2.me/submissions/0579e355-94e8-4470-8908-1245ac66de80

import Definitions.hex_40.hex_53.Def_Submission_ThreeSum_LocalMaskGraph
import Definitions.hex_be.hex_63.Def_Submission_ThreeSum_LightHashHistogram
import Definitions.hex_27.hex_02.Def_Submission_ThreeSum_LightResidueHistogram
import Definitions.hex_a9.hex_47.Def_Submission_ThreeSum_LocalMaskHashes
import Theorems.hex_05.hex_e8.Thm_ThreeSum_LightResidues_residue_lt
import Theorems.hex_e9.hex_b8.Thm_ThreeSum_LocalCoverBounds_localPrime_pos


set_option autoImplicit false
open ThreeSum ThreeSum.LocalMaskHashes
open Finset LocalMaskGraph LocalHashMoments LocalCoverBounds
variable {h L k : ℕ}
namespace ThreeSum.LocalMaskHashes
theorem _root_.solution (w : Weight L (LocalField h)) (k i : ℕ) :
    rightCode w k i < localPrime h := by
  unfold rightCode LightHashHistogram.code
  exact LightResidues.residue_lt (localPrime_pos h) 1 _
end ThreeSum.LocalMaskHashes
