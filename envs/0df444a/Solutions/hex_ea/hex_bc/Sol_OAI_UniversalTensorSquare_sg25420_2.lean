-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25420
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:11.514898+00:00
-- url     : https://prove2.me/submissions/079fb4f8-2679-4943-a065-6f7152d1abb3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_f0.hex_d8.Thm_OAI_UniversalTensorSquare_sg9778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,5,5,5,5,4,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9778

end UniversalTensorSquare
end
end OAI
