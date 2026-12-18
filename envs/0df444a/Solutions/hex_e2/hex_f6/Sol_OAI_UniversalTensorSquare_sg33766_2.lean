-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33766
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:22.887997+00:00
-- url     : https://prove2.me/submissions/3050682f-6860-43ae-b478-0ba270627a51

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_80.hex_0e.Thm_OAI_UniversalTensorSquare_sg17310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,8,8,4,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17310

end UniversalTensorSquare
end
end OAI
