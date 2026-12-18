-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18806
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:06.332012+00:00
-- url     : https://prove2.me/submissions/72e979c7-f5bd-480b-bc2a-6fd7555f52ec

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_58.Thm_OAI_UniversalTensorSquare_sg841
import Theorems.hex_1c.hex_16.Thm_OAI_UniversalTensorSquare_sg8069

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,3,3,3,2,1,1,1,1,1,1,1] [10,7,4,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg841 _root_.OAI.UniversalTensorSquare.sg8069

end UniversalTensorSquare
end
end OAI
