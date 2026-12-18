-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12323
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:32.943625+00:00
-- url     : https://prove2.me/submissions/eb6c0b34-405d-44ac-9811-40e0f583f81f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_72.Thm_OAI_UniversalTensorSquare_sg4058
import Theorems.hex_9a.hex_0e.Thm_OAI_UniversalTensorSquare_sg248

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [11,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4058 _root_.OAI.UniversalTensorSquare.sg248

end UniversalTensorSquare
end
end OAI
