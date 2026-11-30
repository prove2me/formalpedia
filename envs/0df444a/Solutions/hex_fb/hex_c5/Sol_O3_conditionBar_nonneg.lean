-- Prove2me | solution 1 for O3.conditionBar_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:08.735678+00:00
-- url     : https://prove2.me/submissions/e54ce43a-5673-4ed4-ab98-c06275f6a426

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_04.hex_5e.Thm_O3_one_le_conditionBar

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    0 ≤ P.conditionBar := (zero_le_one.trans (one_le_conditionBar P))
end O3
