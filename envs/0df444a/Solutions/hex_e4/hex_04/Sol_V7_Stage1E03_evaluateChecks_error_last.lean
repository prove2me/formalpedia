-- Prove2me | solution 1 for V7.Stage1E03.evaluateChecks_error_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:27:06.728983+00:00
-- url     : https://prove2.me/submissions/f4e6834c-5c07-4661-8893-f491d2fedc58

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
      prior.getLast? = some failed :=
  fun h => (evaluateChecks_error_characterization p M checks prior failed h).2.1
end V7.Stage1E03
