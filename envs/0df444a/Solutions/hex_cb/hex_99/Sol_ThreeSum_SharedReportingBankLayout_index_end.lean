-- Prove2me | solution 1 for ThreeSum.SharedReportingBankLayout.index_end
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:07:32.182195+00:00
-- url     : https://prove2.me/submissions/03b30440-6516-448d-9b8d-cf749f7f0150

import Definitions.hex_4a.hex_77.Def_Submission_ThreeSum_SharedReportingBankData
import Definitions.hex_59.hex_82.Def_Submission_ThreeSum_LightDownsetSize
import Definitions.hex_3b.hex_38.Def_Submission_ThreeSum_SharedReportingBankLayout

set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankLayout
open Light SubsetAddress LightPascal LightReportingPrefixCatalog LightReportingSuffixCatalog
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
namespace ThreeSum.SharedReportingBankLayout
theorem _root_.solution (base h J k boxCut : ℕ) :
    index base h J k boxCut+count h k ≤ work base h J k boxCut := by
  unfold index work
  omega
end ThreeSum.SharedReportingBankLayout
