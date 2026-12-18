-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35680
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:03.52267+00:00
-- url     : https://prove2.me/submissions/52ffda47-2c0c-458b-834d-eb0540ea4e64

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_ac.hex_d9.Thm_OAI_UniversalTensorSquare_sg14566
import Theorems.hex_e6.hex_dc.Thm_OAI_UniversalTensorSquare_sg20742

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,6,6,6,5,5,5,3,2,2,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [8,6,5,4,4,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg14566
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20742

end UniversalTensorSquare
end
end OAI
