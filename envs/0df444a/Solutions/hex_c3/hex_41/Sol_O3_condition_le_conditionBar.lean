-- Prove2me | solution 1 for O3.condition_le_conditionBar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:16.757036+00:00
-- url     : https://prove2.me/submissions/fde25499-7cfd-4856-9941-926b7cf38891

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    P.condition ≤ P.conditionBar := le_max_right _ _
end O3
