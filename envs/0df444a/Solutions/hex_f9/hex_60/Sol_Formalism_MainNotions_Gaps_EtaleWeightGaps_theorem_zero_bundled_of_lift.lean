-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_bundled_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:05:28.173999+00:00
-- url     : https://prove2.me/submissions/b87ea0d0-0f4e-4c4a-9fd7-34b8d542373a

import Definitions.hex_df.hex_c0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthBaseT0
import Definitions.hex_bd.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthPoleInLift
import Definitions.hex_a8.hex_60.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLengths
import Definitions.hex_e2.hex_a1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLift
import Theorems.hex_32.hex_5b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_of_named_inputs
import Theorems.hex_33.hex_a8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_bundled_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {D : D7} {B : Formalism.MainNotions.WeightFamilies.Prov D} {P : Formalism.MainNotions.ModuliIntegralCharts.Prov D} (hL : LiftAll D B P) :
    Conclusion1Of2 (D := D) (B := B) (P := P) :=
  theorem_zero_bundled_of_split hL theorem_zero_of_named_inputs
end Formalism.MainNotions.Gaps.EtaleWeightGaps
