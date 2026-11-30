-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_QAt_qat_of_bridge__79649f7d39e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:00:39.983639+00:00
-- url     : https://prove2.me/submissions/7a715013-eebb-4833-9f7d-f4ac0b491cf2

import Definitions.hex_2e.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
import Definitions.hex_af.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QuotLocalOfQuotientLength
import Definitions.hex_f3.hex_cd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_LenDescentOfLengthBaseChangeLocal
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Theorems.hex_a8.hex_5b.Thm_Formalism_L2_Pj_QAt_lenDescent_holds
import Theorems.hex_83.hex_33.Thm_Formalism_L2_Pj_QAt_qat_of_bridge
import Theorems.hex_e5.hex_10.Thm_Formalism_L2_Pj_QAt_quotLocal_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions
variable {D : D7}
namespace Formalism.L2.Pj.QAt
theorem _root_.solution (large₂ : SizeData₂ D) (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j)
    (CR Ck Ch Ah Cc Ac T c : ℝ) (hlat : Submodule.IsLattice B.KO (B.Mlat j ka))
    (hbr : QBridgeAt large₂ B j ka CR Ch Ah Cc Ac T c) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.QAt large₂ B j ka CR Ck Ch Ah Cc Ac T c :=
  qat_of_bridge quotLocal_holds lenDescent_holds large₂ B j ka CR Ck Ch Ah Cc Ac T c hlat hbr
end Formalism.L2.Pj.QAt
