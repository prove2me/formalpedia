-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:31.432016+00:00
-- url     : https://prove2.me/submissions/e5f4895f-05d4-494c-9b54-ea10d9dbf422

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1] [4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
