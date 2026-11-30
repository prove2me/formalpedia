-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.partners_factors_of_kernel_smith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:44.983045+00:00
-- url     : https://prove2.me/submissions/33b9e8eb-cfa2-46c6-adfb-a425d13a9ed6

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_77.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_partners_factors_of_smith_count
import Theorems.hex_0b.hex_96.Thm_Formalism_MainNotions_ColumnSystems_Pf_countSmithAt_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hSm : RestSmith) (hK : RestKerSmith) : PartnersToFactors :=
  partners_factors_of_smith_count hSm (TransportedAlt.mono (fun _ _ _ _ _ _ _ _ _ _ h => countSmithAt_of h) hK)
end Formalism.MainNotions.ColumnSystems.Pf
