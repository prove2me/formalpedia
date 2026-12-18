-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27442
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:37.191698+00:00
-- url     : https://prove2.me/submissions/a62c0ed6-f521-40d3-9562-ed52f8b466bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_02.hex_4f.Thm_OAI_UniversalTensorSquare_sg10311

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,4,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10311

end UniversalTensorSquare
end
end OAI
