-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14020
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:36.994738+00:00
-- url     : https://prove2.me/submissions/5dc58a7c-376a-48c6-b727-02f7b191ef28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c7.hex_06.Thm_OAI_UniversalTensorSquare_sg4979
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,4,3,2,1,1,1,1,1,1,1,1,1,1] [6,6,5,5,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4979 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
