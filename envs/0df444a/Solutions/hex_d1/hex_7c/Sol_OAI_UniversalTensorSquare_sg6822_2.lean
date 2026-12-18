-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6822
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:29.291043+00:00
-- url     : https://prove2.me/submissions/84f4f701-dbf9-4ec1-acc2-3d1af8e22d08

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_b0.Thm_OAI_UniversalTensorSquare_sg615
import Theorems.hex_e4.hex_83.Thm_OAI_UniversalTensorSquare_sg1379

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [5,5,5,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg615 _root_.OAI.UniversalTensorSquare.sg1379

end UniversalTensorSquare
end
end OAI
