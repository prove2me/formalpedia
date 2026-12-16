-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2921
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:17.269087+00:00
-- url     : https://prove2.me/submissions/98114710-27f3-4c49-be97-2d482a5008fd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c7.hex_9b.Thm_OAI_UniversalTensorSquare_sg88
import Theorems.hex_f8.hex_31.Thm_OAI_UniversalTensorSquare_sg315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,2,1,1] [4,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg88 _root_.OAI.UniversalTensorSquare.sg315

end UniversalTensorSquare
end
end OAI
