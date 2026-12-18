-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25550
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:32.938755+00:00
-- url     : https://prove2.me/submissions/c36bd62c-6189-4e67-8ed6-46cb38180c42

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_49.hex_50.Thm_OAI_UniversalTensorSquare_sg10376

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,4,3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10376

end UniversalTensorSquare
end
end OAI
