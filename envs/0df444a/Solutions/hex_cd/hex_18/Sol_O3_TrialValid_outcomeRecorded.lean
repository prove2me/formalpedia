-- Prove2me | solution 1 for O3.TrialValid.outcomeRecorded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:54:05.81235+00:00
-- url     : https://prove2.me/submissions/ff98dea6-c072-4cf6-b09e-63882bc16eb2

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle

set_option autoImplicit true
open O3
namespace O3
namespace TrialValid
theorem _root_.solution {report : TrialReport d}
    (h : TrialValid oracle gradientSize eps L R M D report) :
    report.OutcomeRecorded := h.2.1
end TrialValid
end O3
