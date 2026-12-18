-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:11.341263+00:00
-- url     : https://prove2.me/submissions/5ca3355c-ad0f-438e-b222-175544fe6c61

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dd.Thm_OAI_UniversalTensorSquare_sg20712
import Theorems.hex_86.hex_94.Thm_OAI_UniversalTensorSquare_sg16266

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,8,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20712 _root_.OAI.UniversalTensorSquare.sg16266

end UniversalTensorSquare
end
end OAI
