-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38944
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:03.54549+00:00
-- url     : https://prove2.me/submissions/7f4dd894-7377-4b3a-9846-6b1ed2ff1ba3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_f9.hex_42.Thm_OAI_UniversalTensorSquare_sg17754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,6,6,5,5,5,5,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17754

end UniversalTensorSquare
end
end OAI
