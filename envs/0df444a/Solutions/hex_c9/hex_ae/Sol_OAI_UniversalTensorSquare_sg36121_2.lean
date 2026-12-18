-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:27.660032+00:00
-- url     : https://prove2.me/submissions/882573c6-76b1-4243-951d-4425db2f5d24

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_e9.Thm_OAI_UniversalTensorSquare_sg20739
import Theorems.hex_c2.hex_bd.Thm_OAI_UniversalTensorSquare_sg16476

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,5,5,4,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20739 _root_.OAI.UniversalTensorSquare.sg16476

end UniversalTensorSquare
end
end OAI
