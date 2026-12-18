-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11864
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:45.928643+00:00
-- url     : https://prove2.me/submissions/0987cfd8-7b55-4c71-8fa7-3a16d5e49bcf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_56.Thm_OAI_UniversalTensorSquare_sg809
import Theorems.hex_34.hex_e6.Thm_OAI_UniversalTensorSquare_sg2549

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [5,5,5,4,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg809 _root_.OAI.UniversalTensorSquare.sg2549

end UniversalTensorSquare
end
end OAI
