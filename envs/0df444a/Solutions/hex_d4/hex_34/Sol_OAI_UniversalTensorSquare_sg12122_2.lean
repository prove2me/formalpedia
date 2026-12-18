-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12122
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:17.568066+00:00
-- url     : https://prove2.me/submissions/194b242c-b3f5-4d92-9dbc-280324d8fd53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,2,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
