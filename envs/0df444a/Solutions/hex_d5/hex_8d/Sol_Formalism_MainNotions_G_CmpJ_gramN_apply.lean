-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.gramN_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:39:08.097765+00:00
-- url     : https://prove2.me/submissions/ad6f2488-440a-44e3-8a9d-a94ee33138c3

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_c4.hex_b7.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelsOfChChartsCover
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_f1.hex_9d.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsi
import Definitions.hex_f8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocGoodLocJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (D : D7) (i : ℕ) (hi : i ≤ D.R.m) (x y : Fin (D.R.N i)) :
    gramN D i hi x y = (D.sp.X i).gram (Fin.cast (rankN D i hi).symm x) (Fin.cast (rankN D i hi).symm y) := rfl
end Formalism.MainNotions.G.CmpJ
