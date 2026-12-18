-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6943
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:35.328355+00:00
-- url     : https://prove2.me/submissions/e54b4f8b-1d4d-4c42-a438-7134a02404e9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg998 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI
