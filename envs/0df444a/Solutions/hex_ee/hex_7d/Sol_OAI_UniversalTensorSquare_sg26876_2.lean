-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26876
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:38.020695+00:00
-- url     : https://prove2.me/submissions/b4efa3ff-9d83-4135-b607-a2aa4a1a9c34

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_2e.Thm_OAI_UniversalTensorSquare_sg7453
import Theorems.hex_9b.hex_e4.Thm_OAI_UniversalTensorSquare_sg11304

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,5,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7453 _root_.OAI.UniversalTensorSquare.sg11304

end UniversalTensorSquare
end
end OAI
