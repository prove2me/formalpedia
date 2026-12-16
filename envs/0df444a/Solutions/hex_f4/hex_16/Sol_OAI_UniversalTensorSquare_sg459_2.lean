-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg459
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:16.475215+00:00
-- url     : https://prove2.me/submissions/7d00a4d7-8e71-4e53-bb6b-8e55280416af

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_a9.hex_07.Thm_OAI_UniversalTensorSquare_sg89

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,1,1,1,1] [3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg89

end UniversalTensorSquare
end
end OAI
