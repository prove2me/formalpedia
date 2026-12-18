-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36076
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:21.596195+00:00
-- url     : https://prove2.me/submissions/18ad40c6-7976-4b1a-bbd6-1e27cd87732b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_64.hex_0b.Thm_OAI_UniversalTensorSquare_sg17422

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,7,6,5,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17422

end UniversalTensorSquare
end
end OAI
