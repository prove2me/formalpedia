-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38525
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:50.472152+00:00
-- url     : https://prove2.me/submissions/00908e37-6b37-497f-a4a8-1d982e5dfd9e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_5d.hex_47.Thm_OAI_UniversalTensorSquare_sg17298

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,6,4,4,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17298

end UniversalTensorSquare
end
end OAI
