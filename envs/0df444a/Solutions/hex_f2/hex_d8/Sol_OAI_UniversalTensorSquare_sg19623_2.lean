-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19623
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:46.837678+00:00
-- url     : https://prove2.me/submissions/dde8a343-d68a-44ec-b88c-8bcdc2e7fd54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9d.hex_9d.Thm_OAI_UniversalTensorSquare_sg8891
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,4,3,2,1,1,1,1,1,1,1,1] [4,4,3,3,3,3,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8891 _root_.OAI.UniversalTensorSquare.sg889

end UniversalTensorSquare
end
end OAI
