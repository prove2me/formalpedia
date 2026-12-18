-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29832
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:38.619507+00:00
-- url     : https://prove2.me/submissions/c90a0d02-a6ea-45fa-9c1a-b0ca083d6c45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_f0.hex_d8.Thm_OAI_UniversalTensorSquare_sg9778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,4,4,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8666 _root_.OAI.UniversalTensorSquare.sg9778

end UniversalTensorSquare
end
end OAI
