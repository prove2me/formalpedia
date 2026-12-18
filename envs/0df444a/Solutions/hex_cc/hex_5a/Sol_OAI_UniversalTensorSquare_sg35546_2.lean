-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35546
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:27.768873+00:00
-- url     : https://prove2.me/submissions/2137860c-c67c-4a1c-8125-065784e8f40e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
import Theorems.hex_8c.hex_c6.Thm_OAI_UniversalTensorSquare_sg17231

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,7,6,6,6,6,6,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20533 _root_.OAI.UniversalTensorSquare.sg17231

end UniversalTensorSquare
end
end OAI
