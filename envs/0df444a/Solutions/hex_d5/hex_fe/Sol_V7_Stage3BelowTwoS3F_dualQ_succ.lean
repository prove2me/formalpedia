-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.dualQ_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:28.025485+00:00
-- url     : https://prove2.me/submissions/21e86fc8-aab7-4071-982f-254a2a79775e

import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    dualQ p n oracle (k + 1) =
      dualQ p n oracle k -
        increment n (n - 1 - k) • belowMirrorMap p (dualR p n oracle k) := by
  rw [dualQ]
end V7.Stage3BelowTwoS3F
