-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:58.998713+00:00
-- url     : https://prove2.me/submissions/064f7ed4-df54-462b-9a61-a244cc9d7cbc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_e1.hex_ec.Thm_OAI_UniversalTensorSquare_sg10336

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,6,5,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10336

end UniversalTensorSquare
end
end OAI
