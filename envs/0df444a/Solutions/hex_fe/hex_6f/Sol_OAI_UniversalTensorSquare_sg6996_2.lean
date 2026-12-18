-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6996
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:53.298301+00:00
-- url     : https://prove2.me/submissions/08da1ad7-c6cd-47c4-9d8c-ca6d360ddda0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998
import Theorems.hex_73.hex_44.Thm_OAI_UniversalTensorSquare_sg1016

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [6,6,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg998 _root_.OAI.UniversalTensorSquare.sg1016

end UniversalTensorSquare
end
end OAI
