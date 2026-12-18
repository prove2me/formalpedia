-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41883
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:15.648485+00:00
-- url     : https://prove2.me/submissions/28e7185d-6770-44ff-b7d9-a590bdede6d4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_cf.Thm_OAI_UniversalTensorSquare_sg20864
import Theorems.hex_e6.hex_98.Thm_OAI_UniversalTensorSquare_sg15933

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,6,6,5,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20864 _root_.OAI.UniversalTensorSquare.sg15933

end UniversalTensorSquare
end
end OAI
