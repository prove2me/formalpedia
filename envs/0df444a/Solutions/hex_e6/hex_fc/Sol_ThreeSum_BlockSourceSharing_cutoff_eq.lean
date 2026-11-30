-- Prove2me | solution 1 for ThreeSum.BlockSourceSharing.cutoff_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:41:41.841109+00:00
-- url     : https://prove2.me/submissions/a11096a5-c2b9-424b-b6f7-9f8168c3fd48

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_e3.hex_c4.Def_Submission_ThreeSum_LightSourceGather
import Definitions.hex_32.hex_b9.Def_Submission_ThreeSum_ReportingHostSuffixCosts
import Definitions.hex_e7.hex_85.Def_Submission_ThreeSum_StageBounds
import Definitions.hex_d3.hex_be.Def_Submission_ThreeSum_BlockSourceSharing

set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceSharing
open BlockEncoding GlobalEncoding BlockIndexedQuery SubsetAddress
open Scales TrimScales CostLedger StageBounds
namespace ThreeSum.BlockSourceSharing
theorem _root_.solution (n : ℕ) :
    2*microHalf (inputBits n)*blockCount (inputBits n) = mu n := by
  unfold mu totalSize microSize microHalf
  ring
end ThreeSum.BlockSourceSharing
