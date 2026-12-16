-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6649
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:32.764948+00:00
-- url     : https://prove2.me/submissions/b315657f-e9b9-426e-a922-231803c79159

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6a.hex_3d.Thm_OAI_UniversalTensorSquare_sg3633
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [5,3,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3633 _root_.OAI.UniversalTensorSquare.sg33

end UniversalTensorSquare
end
end OAI
