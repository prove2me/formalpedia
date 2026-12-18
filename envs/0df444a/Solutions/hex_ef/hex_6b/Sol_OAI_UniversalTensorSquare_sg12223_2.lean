-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12223
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:59.544092+00:00
-- url     : https://prove2.me/submissions/d2b6ffea-e5b2-4f58-b0b7-439913385960

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_ff.Thm_OAI_UniversalTensorSquare_sg2586
import Theorems.hex_5c.hex_cc.Thm_OAI_UniversalTensorSquare_sg774

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,4,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2586 _root_.OAI.UniversalTensorSquare.sg774

end UniversalTensorSquare
end
end OAI
