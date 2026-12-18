-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23916
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:22.028389+00:00
-- url     : https://prove2.me/submissions/0c26fcd9-db61-4faa-88d8-382b02bbe7b9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_08.Thm_OAI_UniversalTensorSquare_sg8489
import Theorems.hex_e4.hex_3c.Thm_OAI_UniversalTensorSquare_sg10271

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,4,3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8489 _root_.OAI.UniversalTensorSquare.sg10271

end UniversalTensorSquare
end
end OAI
