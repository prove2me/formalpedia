-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7965
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.632198+00:00
-- url     : https://prove2.me/submissions/f31cc3a9-5853-48be-abce-5de69085fa31

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5e.hex_b1.Thm_OAI_UniversalTensorSquare_sg749
import Theorems.hex_22.hex_19.Thm_OAI_UniversalTensorSquare_sg839

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [7,5,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg749 _root_.OAI.UniversalTensorSquare.sg839

end UniversalTensorSquare
end
end OAI
