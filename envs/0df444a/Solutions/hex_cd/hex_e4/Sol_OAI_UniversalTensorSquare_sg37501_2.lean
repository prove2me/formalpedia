-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37501
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:51.513485+00:00
-- url     : https://prove2.me/submissions/4c2419ea-f4a8-4979-87fe-671d3460e264

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_d8.hex_0c.Thm_OAI_UniversalTensorSquare_sg17390

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,8,6,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17390

end UniversalTensorSquare
end
end OAI
