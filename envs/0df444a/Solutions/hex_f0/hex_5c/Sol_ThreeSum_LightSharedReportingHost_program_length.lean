-- Prove2me | solution 1 for ThreeSum.LightSharedReportingHost.program_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:45:28.219852+00:00
-- url     : https://prove2.me/submissions/1bd666ac-2733-4f3d-88d4-c784250b38ac

import Definitions.hex_c6.hex_69.Def_Submission_ThreeSum_LightSharedReportingBank
import Definitions.hex_64.hex_e0.Def_Submission_ThreeSum_LightSharedReportingCounts
import Definitions.hex_3a.hex_07.Def_Submission_ThreeSum_SharedReportingBankHeader
import Definitions.hex_e5.hex_d8.Def_Submission_ThreeSum_SourceControlLayout
import Definitions.hex_46.hex_09.Def_Submission_ThreeSum_LightSharedReportingHost

set_option autoImplicit false
open ThreeSum ThreeSum.LightSharedReportingHost
open Light GlobalEncoding SharedReportingBankLayout SharedReportingBankRows
open SharedReportingBankHeader
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
namespace ThreeSum.LightSharedReportingHost
theorem _root_.solution : program.length=75 := rfl
end ThreeSum.LightSharedReportingHost
