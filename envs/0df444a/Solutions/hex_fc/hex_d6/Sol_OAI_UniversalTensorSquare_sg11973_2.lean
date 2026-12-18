-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11973
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:16.308933+00:00
-- url     : https://prove2.me/submissions/17524cc5-256c-42f2-8603-420b5e3976f1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_f4.hex_16.Thm_OAI_UniversalTensorSquare_sg459
import Theorems.hex_4d.hex_29.Thm_OAI_UniversalTensorSquare_sg2551

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,3,3,3,2,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [4,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg459
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2551

end UniversalTensorSquare
end
end OAI
