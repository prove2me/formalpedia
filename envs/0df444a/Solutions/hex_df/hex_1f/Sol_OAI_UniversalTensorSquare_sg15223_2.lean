-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15223
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.399108+00:00
-- url     : https://prove2.me/submissions/d9f10d02-8f65-4e5c-8c79-9347661851b9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_39.Thm_OAI_UniversalTensorSquare_sg217
import Theorems.hex_b2.hex_44.Thm_OAI_UniversalTensorSquare_sg10869

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,2,2,2,1,1] [9,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg217 _root_.OAI.UniversalTensorSquare.sg10869

end UniversalTensorSquare
end
end OAI
