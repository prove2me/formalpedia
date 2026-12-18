-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10500
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:52.395487+00:00
-- url     : https://prove2.me/submissions/567ec7ed-80e9-49c3-88b2-7acc951f29b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [8,8,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1339 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI
