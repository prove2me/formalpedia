-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9797
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:41.217484+00:00
-- url     : https://prove2.me/submissions/daff9271-01f0-4787-abdf-1e5a47353071

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_40.Thm_OAI_UniversalTensorSquare_sg1262
import Theorems.hex_96.hex_fc.Thm_OAI_UniversalTensorSquare_sg1498

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,4,4,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1262 _root_.OAI.UniversalTensorSquare.sg1498

end UniversalTensorSquare
end
end OAI
