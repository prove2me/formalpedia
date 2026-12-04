-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.levGap5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:01:15.829736+00:00
-- url     : https://prove2.me/submissions/6a50da8a-1754-4959-81a7-007e74873f43

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_63.hex_67.Def_Formalism_SharpRestriction_InertJacobiLevels_WeightedTrivialDatumMetricLatticeTrivial
import Definitions.hex_54.hex_21.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ParOfEqBase
import Theorems.hex_5e.hex_99.Thm_Formalism_MainNotions_Gaps_LG_levGap5_of
import Theorems.hex_64.hex_90.Thm_Formalism_MainNotions_Gaps_LG_factClsFinite
import Theorems.hex_7b.hex_3e.Thm_Formalism_MainNotions_Gaps_LG_factFMCard
import Theorems.hex_34.hex_e0.Thm_Formalism_MainNotions_Gaps_LG_factIwLe
import Theorems.hex_3a.hex_a2.Thm_Formalism_MainNotions_Gaps_LG_factSplitG
import Theorems.hex_c6.hex_19.Thm_Formalism_MainNotions_Gaps_LG_factStabTriv
import Theorems.hex_7b.hex_42.Thm_Formalism_MainNotions_Gaps_LevGap_factLb
import Theorems.hex_3d.hex_e3.Thm_Formalism_MainNotions_Gaps_LevGap_factPlacesT
import Theorems.hex_03.hex_8c.Thm_Formalism_MainNotions_Gaps_LevGap_factTNeG
import Theorems.hex_ea.hex_a0.Thm_Formalism_MainNotions_Gaps_LevGap_factTau
import Theorems.hex_a3.hex_de.Thm_Formalism_MainNotions_Gaps_LevGap_factUCompact
import Theorems.hex_11.hex_67.Thm_Formalism_MainNotions_Gaps_LevGap_factUOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
open scoped TensorProduct
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution : Formalism.MainNotions.Inhab.LevelGap :=
  levGap5_of factSplitG Formalism.MainNotions.Gaps.LevGap.factLb factFMCard factIwLe Formalism.MainNotions.Gaps.LevGap.factUCompact
    Formalism.MainNotions.Gaps.LevGap.factUOpen factClsFinite factStabTriv Formalism.MainNotions.Gaps.LevGap.factTNeG
    Formalism.MainNotions.Gaps.LevGap.factPlacesT Formalism.MainNotions.Gaps.LevGap.factTau
end Formalism.MainNotions.Gaps.LG
