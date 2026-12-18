-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26531
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:14.40815+00:00
-- url     : https://prove2.me/submissions/b04167b8-beb4-4611-b180-fb64d1bd26d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_f3.Thm_OAI_UniversalTensorSquare_sg8726
import Theorems.hex_6a.hex_42.Thm_OAI_UniversalTensorSquare_sg9518

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,5,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8726 _root_.OAI.UniversalTensorSquare.sg9518

end UniversalTensorSquare
end
end OAI
