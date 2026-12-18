-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31461
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:19.125062+00:00
-- url     : https://prove2.me/submissions/9e4dbd25-9438-45ca-90f9-89b002b68533

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_23.Thm_OAI_UniversalTensorSquare_sg8753
import Theorems.hex_58.hex_d9.Thm_OAI_UniversalTensorSquare_sg9618

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,6,6,6,4,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8753 _root_.OAI.UniversalTensorSquare.sg9618

end UniversalTensorSquare
end
end OAI
