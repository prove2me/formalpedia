-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10843
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:49:59.722824+00:00
-- url     : https://prove2.me/submissions/4c518453-0b6c-4304-aea4-3633ae33250d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a0.hex_c6.Thm_OAI_UniversalTensorSquare_sg312
import Theorems.hex_aa.hex_6d.Thm_OAI_UniversalTensorSquare_sg2710

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,1,1,1,1,1,1,1,1] [5,3,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg312 _root_.OAI.UniversalTensorSquare.sg2710

end UniversalTensorSquare
end
end OAI
