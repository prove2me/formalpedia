-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6684
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:53.301891+00:00
-- url     : https://prove2.me/submissions/6762a768-7366-456f-a675-827e007f2eaa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_90.Thm_OAI_UniversalTensorSquare_sg943
import Theorems.hex_f9.hex_fb.Thm_OAI_UniversalTensorSquare_sg1040

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [5,5,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg943 _root_.OAI.UniversalTensorSquare.sg1040

end UniversalTensorSquare
end
end OAI
