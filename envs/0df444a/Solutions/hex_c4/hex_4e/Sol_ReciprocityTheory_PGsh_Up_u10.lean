-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.u10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:13:54.816487+00:00
-- url     : https://prove2.me/submissions/534206d5-a6fe-4e84-80e0-e548d4db96c0

import Definitions.hex_25.hex_3b.Def_ReciprocityTheory_DualLattices_LengthDegreeOfFrobenius
import Definitions.hex_81.hex_52.Def_ReciprocityTheory_DualLattices_FrobeniusOfGroupDivisorsRank
import Definitions.hex_46.hex_1f.Def_ReciprocityTheory_DualLattices_U10
import Theorems.hex_25.hex_27.Thm_ReciprocityTheory_PGsh_Up_lengthDegree_of_frobenius
import Theorems.hex_2c.hex_95.Thm_ReciprocityTheory_PGsh_Up_u7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
namespace ReciprocityTheory.PGsh.Up
theorem _root_.solution : CokernelLowerBoundStatement := lengthDegree_of_frobenius u7
end ReciprocityTheory.PGsh.Up
