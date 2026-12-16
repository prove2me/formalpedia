-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4504
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:49.395547+00:00
-- url     : https://prove2.me/submissions/034e0764-ffdd-4d58-94b5-29812ec6e9d8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4a.hex_46.Thm_OAI_UniversalTensorSquare_sg636
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,3,1] [4,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg636 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
