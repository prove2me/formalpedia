-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11251
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:01.679397+00:00
-- url     : https://prove2.me/submissions/f32e350f-e3ac-4fa6-bdbe-7b00663b0003

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808
import Theorems.hex_5c.hex_4e.Thm_OAI_UniversalTensorSquare_sg2373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg808 _root_.OAI.UniversalTensorSquare.sg2373

end UniversalTensorSquare
end
end OAI
