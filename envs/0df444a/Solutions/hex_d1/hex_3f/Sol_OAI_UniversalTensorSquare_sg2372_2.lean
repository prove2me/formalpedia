-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2372
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:07.541889+00:00
-- url     : https://prove2.me/submissions/d5c08ef1-7e97-42be-bef5-7b8d81872c92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1] [3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI
