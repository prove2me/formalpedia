-- Prove2me | solution 1 for Formalism.L2.Col.localLevelIsKOne_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:43.365498+00:00
-- url     : https://prove2.me/submissions/3a56d1ab-e224-433c-a1d6-515ee82f57aa

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Theorems.hex_7b.hex_6b.Thm_Formalism_L2_Col_localLevelIsKOneAtT_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat}
namespace Formalism.L2.Col
theorem _root_.solution (d : ColDat) : LocalLevelIsKOneEverywhere d := fun u i => localLevelIsKOneAtT_holds d.sp.cm d.hX d.hPr u (d.lev i)
end Formalism.L2.Col
