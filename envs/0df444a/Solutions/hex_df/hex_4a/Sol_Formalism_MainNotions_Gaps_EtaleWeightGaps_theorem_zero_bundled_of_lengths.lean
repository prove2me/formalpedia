-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_bundled_of_lengths
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:14:00.222134+00:00
-- url     : https://prove2.me/submissions/e19baa7b-5bed-45b3-b7cf-7ca181c8114f

import Definitions.hex_1f.hex_d5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocal
import Definitions.hex_a3.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalCOfLen
import Definitions.hex_a8.hex_60.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLengths
import Theorems.hex_4f.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_split_of_lengths
import Theorems.hex_33.hex_a8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_bundled_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hLf : LiftAll D B P) (hLB : LenBaseAll D B P) (hLP : LenPoleLAll D B P) :
    Conclusion1Of2 (D := D) (B := B) (P := P) := theorem_zero_bundled_of_split hLf (theorem_zero_split_of_lengths hLB hLP)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
