-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39741
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:48.009707+00:00
-- url     : https://prove2.me/submissions/907d9f6e-5d46-4a49-b305-5147ca344b36

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_c7.Thm_OAI_UniversalTensorSquare_sg20716
import Theorems.hex_06.hex_62.Thm_OAI_UniversalTensorSquare_sg16321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,7,5,5,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20716 _root_.OAI.UniversalTensorSquare.sg16321

end UniversalTensorSquare
end
end OAI
