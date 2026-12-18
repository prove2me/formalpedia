-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9778
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:29.749947+00:00
-- url     : https://prove2.me/submissions/04cc42b6-9596-44e8-b391-5521c9ddad0b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,3,3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1762 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
