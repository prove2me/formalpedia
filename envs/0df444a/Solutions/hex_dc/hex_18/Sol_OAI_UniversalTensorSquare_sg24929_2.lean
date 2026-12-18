-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24929
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:27.391964+00:00
-- url     : https://prove2.me/submissions/f9276c33-8ae5-48f0-a6b4-2c0773e01115

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_f0.hex_53.Thm_OAI_UniversalTensorSquare_sg9042

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,5,5,4,2,2,2] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [4,4,4,4,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg4747
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9042

end UniversalTensorSquare
end
end OAI
