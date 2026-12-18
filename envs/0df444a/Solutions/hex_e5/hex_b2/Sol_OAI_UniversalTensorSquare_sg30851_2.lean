-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30851
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:13.340187+00:00
-- url     : https://prove2.me/submissions/f261f33b-2c77-4731-a841-2d0721c6a9dd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_fd.hex_90.Thm_OAI_UniversalTensorSquare_sg7780
import Theorems.hex_55.hex_aa.Thm_OAI_UniversalTensorSquare_sg9295

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,4,4,4,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,3,2,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7780
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9295

end UniversalTensorSquare
end
end OAI
