-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11212
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:01.657674+00:00
-- url     : https://prove2.me/submissions/c2039c31-cf68-4ba8-ad6d-bf50d96cf65d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a4.hex_ae.Thm_OAI_UniversalTensorSquare_sg1947
import Theorems.hex_bd.hex_3e.Thm_OAI_UniversalTensorSquare_sg1500

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1947 _root_.OAI.UniversalTensorSquare.sg1500

end UniversalTensorSquare
end
end OAI
