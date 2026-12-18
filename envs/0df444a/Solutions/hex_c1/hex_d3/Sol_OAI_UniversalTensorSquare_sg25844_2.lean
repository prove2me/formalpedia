-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25844
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:11.167611+00:00
-- url     : https://prove2.me/submissions/1e1418f3-8529-4d76-9b29-581196496ca3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_43.Thm_OAI_UniversalTensorSquare_sg8794
import Theorems.hex_9a.hex_b6.Thm_OAI_UniversalTensorSquare_sg9217

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,4,3,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8794 _root_.OAI.UniversalTensorSquare.sg9217

end UniversalTensorSquare
end
end OAI
