-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9932
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:38.976713+00:00
-- url     : https://prove2.me/submissions/fa08ca1b-0ca1-4e97-a8f2-4399b0d45430

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a4.hex_ae.Thm_OAI_UniversalTensorSquare_sg1947
import Theorems.hex_18.hex_a0.Thm_OAI_UniversalTensorSquare_sg814

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,5,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1947 _root_.OAI.UniversalTensorSquare.sg814

end UniversalTensorSquare
end
end OAI
