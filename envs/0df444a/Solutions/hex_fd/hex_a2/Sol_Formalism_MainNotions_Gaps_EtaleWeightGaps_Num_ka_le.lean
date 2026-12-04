-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.ka_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:52.160485+00:00
-- url     : https://prove2.me/submissions/ca95d7e3-a396-4ef0-b156-509453030afd

import Definitions.hex_e1.hex_ce.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_DiscriminantPowEightLeSqrt
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Theorems.hex_16.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eTq
import Theorems.hex_d7.hex_5f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eQ
import Theorems.hex_cc.hex_3b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_ekl
import Theorems.hex_c9.hex_a8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_enV
import Theorems.hex_cd.hex_69.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_sK
import Theorems.hex_21.hex_41.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_ka_size_le
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of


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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
theorem _root_.solution : (runOf T S hZ).ka.size ≤ 4 * ((D.R.f : ℝ) * D.R.r) * L.sc.b := by
  refine (rn_of T S hZ).sK ?_
  have h := (runOf T S hZ).ka_size_le
  rw [ekl, eTq, eQ, enV T] at h
  exact h
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
