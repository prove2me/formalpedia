-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31090
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:37.644636+00:00
-- url     : https://prove2.me/submissions/414c1377-20e6-495d-b943-9b9e3635d7a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_a4.Thm_OAI_UniversalTensorSquare_sg8798
import Theorems.hex_56.hex_83.Thm_OAI_UniversalTensorSquare_sg9384

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,6,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8798 _root_.OAI.UniversalTensorSquare.sg9384

end UniversalTensorSquare
end
end OAI
