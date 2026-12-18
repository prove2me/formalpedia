-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33953
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:54.274496+00:00
-- url     : https://prove2.me/submissions/d309d44f-7df7-4e98-91cc-d51e03236917

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_0d.Thm_OAI_UniversalTensorSquare_sg19620
import Theorems.hex_31.hex_c0.Thm_OAI_UniversalTensorSquare_sg19211

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,7,5,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19620 _root_.OAI.UniversalTensorSquare.sg19211

end UniversalTensorSquare
end
end OAI
