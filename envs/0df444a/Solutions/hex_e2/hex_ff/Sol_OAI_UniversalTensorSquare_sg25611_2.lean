-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25611
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:46.304598+00:00
-- url     : https://prove2.me/submissions/686b153a-b321-4305-8ecd-e30e08abc004

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_49.hex_88.Thm_OAI_UniversalTensorSquare_sg8350
import Theorems.hex_e9.hex_b5.Thm_OAI_UniversalTensorSquare_sg10658

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8350 _root_.OAI.UniversalTensorSquare.sg10658

end UniversalTensorSquare
end
end OAI
