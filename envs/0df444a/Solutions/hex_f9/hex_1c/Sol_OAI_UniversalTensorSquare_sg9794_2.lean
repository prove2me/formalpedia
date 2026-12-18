-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9794
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:29.813388+00:00
-- url     : https://prove2.me/submissions/52b9c81d-ebed-4e04-bcda-14ed6946ce77

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d7.hex_b8.Thm_OAI_UniversalTensorSquare_sg2893
import Theorems.hex_a0.hex_c6.Thm_OAI_UniversalTensorSquare_sg312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,4,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2893 _root_.OAI.UniversalTensorSquare.sg312

end UniversalTensorSquare
end
end OAI
