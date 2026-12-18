-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38461
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:47.666528+00:00
-- url     : https://prove2.me/submissions/97267129-13e0-475a-83d4-2dd905761ef6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_9e.hex_59.Thm_OAI_UniversalTensorSquare_sg17456

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,6,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17456

end UniversalTensorSquare
end
end OAI
