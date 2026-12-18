-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12828
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:33.667757+00:00
-- url     : https://prove2.me/submissions/7c647a28-068e-4408-baac-23daff4f017d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f4.hex_29.Thm_OAI_UniversalTensorSquare_sg1895
import Theorems.hex_5a.hex_42.Thm_OAI_UniversalTensorSquare_sg3004

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,3,2,1,1,1,1,1,1,1,1,1,1] [6,6,4,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1895 _root_.OAI.UniversalTensorSquare.sg3004

end UniversalTensorSquare
end
end OAI
