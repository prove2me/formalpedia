-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22248
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:44.364487+00:00
-- url     : https://prove2.me/submissions/3b8ab060-c1ad-45b6-b719-842d139b0ee3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_8a.hex_8d.Thm_OAI_UniversalTensorSquare_sg7344

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,8,5,4,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7344

end UniversalTensorSquare
end
end OAI
