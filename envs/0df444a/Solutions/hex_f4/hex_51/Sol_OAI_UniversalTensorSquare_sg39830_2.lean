-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39830
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:53.685854+00:00
-- url     : https://prove2.me/submissions/6567446f-111e-494e-a5a3-101d9888801a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_52.hex_e5.Thm_OAI_UniversalTensorSquare_sg20860
import Theorems.hex_fb.hex_c2.Thm_OAI_UniversalTensorSquare_sg15805

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,8,6,6,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20860 _root_.OAI.UniversalTensorSquare.sg15805

end UniversalTensorSquare
end
end OAI
