-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37754
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:05.434672+00:00
-- url     : https://prove2.me/submissions/aac11b38-84ef-4a49-ae91-9ae6b808161f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dd.Thm_OAI_UniversalTensorSquare_sg20712
import Theorems.hex_44.hex_49.Thm_OAI_UniversalTensorSquare_sg16310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,6,6,6,6,4,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20712 _root_.OAI.UniversalTensorSquare.sg16310

end UniversalTensorSquare
end
end OAI
