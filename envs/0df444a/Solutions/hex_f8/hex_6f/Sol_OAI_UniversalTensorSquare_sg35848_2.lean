-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35848
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:29.942557+00:00
-- url     : https://prove2.me/submissions/781aedad-dd04-46bb-91ea-ce38dfb1fdf6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_64.hex_0b.Thm_OAI_UniversalTensorSquare_sg17422

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,7,7,6,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17422

end UniversalTensorSquare
end
end OAI
