-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26692
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:16.197008+00:00
-- url     : https://prove2.me/submissions/16a59908-3aa3-45b5-bc7e-d1c62f294826

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_5c.hex_98.Thm_OAI_UniversalTensorSquare_sg10279

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,5,5,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10279

end UniversalTensorSquare
end
end OAI
