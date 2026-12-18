-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14713
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.120489+00:00
-- url     : https://prove2.me/submissions/0ff8fbb3-22a4-45e6-aa52-29d2981615d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_11.hex_e2.Thm_OAI_UniversalTensorSquare_sg2721
import Theorems.hex_c6.hex_cd.Thm_OAI_UniversalTensorSquare_sg2921

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,5,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2721 _root_.OAI.UniversalTensorSquare.sg2921

end UniversalTensorSquare
end
end OAI
