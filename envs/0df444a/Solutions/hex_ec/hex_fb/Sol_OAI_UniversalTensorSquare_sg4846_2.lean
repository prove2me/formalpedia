-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4846
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:54.143361+00:00
-- url     : https://prove2.me/submissions/5b81f3f3-063c-44ab-994b-43f0dbae63ce

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,1,1,1,1,1,1,1] [3,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg178 _root_.OAI.UniversalTensorSquare.sg889

end UniversalTensorSquare
end
end OAI
