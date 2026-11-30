-- Prove2me | solution 1 for V7.Stage1E03.evaluateChecks_error_failed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:34.022363+00:00
-- url     : https://prove2.me/submissions/1307fe60-f8ed-42cf-b3d3-3a1a8921873f

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Theorems.hex_4f.hex_8e.Thm_V7_Stage1E03_evaluateChecks_error_characterization

set_option autoImplicit true
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (p M : ℝ)
    {checks prior : List (ObservableGuardCheck d)} {failed} :
    evaluateChecks p M checks = .error (prior, failed) →
      ¬ CheckHolds p M failed :=
  fun h => (evaluateChecks_error_characterization p M checks prior failed h).2.2.2
end V7.Stage1E03
