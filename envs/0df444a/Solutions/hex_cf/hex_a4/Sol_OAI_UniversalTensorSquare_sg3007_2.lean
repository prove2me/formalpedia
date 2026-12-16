-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:19.026975+00:00
-- url     : https://prove2.me/submissions/910e7205-85d5-48f0-a931-c8386570751a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_b0.Thm_OAI_UniversalTensorSquare_sg615
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg615 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
