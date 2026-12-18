-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33180
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:31.586674+00:00
-- url     : https://prove2.me/submissions/9ec55b6b-0638-4988-9a8c-397786eddf59

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7b.hex_a0.Thm_OAI_UniversalTensorSquare_sg20423
import Theorems.hex_a2.hex_f8.Thm_OAI_UniversalTensorSquare_sg18141

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,8,5,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20423 _root_.OAI.UniversalTensorSquare.sg18141

end UniversalTensorSquare
end
end OAI
