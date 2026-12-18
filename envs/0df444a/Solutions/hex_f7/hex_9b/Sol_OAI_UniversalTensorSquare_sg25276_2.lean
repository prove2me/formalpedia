-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25276
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:27.54657+00:00
-- url     : https://prove2.me/submissions/617e9050-0217-4aa0-bb62-02e9d8715ad0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_b2.hex_20.Thm_OAI_UniversalTensorSquare_sg9730

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,5,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9730

end UniversalTensorSquare
end
end OAI
