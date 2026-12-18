-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35914
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:40.871995+00:00
-- url     : https://prove2.me/submissions/50698895-e580-4cea-b6ac-0fab3b14042e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_18.Thm_OAI_UniversalTensorSquare_sg20525
import Theorems.hex_3b.hex_4f.Thm_OAI_UniversalTensorSquare_sg17404

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,6,5,5,5,5,5,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20525 _root_.OAI.UniversalTensorSquare.sg17404

end UniversalTensorSquare
end
end OAI
