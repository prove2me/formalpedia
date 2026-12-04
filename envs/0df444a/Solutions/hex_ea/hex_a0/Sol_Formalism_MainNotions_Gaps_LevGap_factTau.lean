-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.factTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:29:37.438925+00:00
-- url     : https://prove2.me/submissions/9d5d1476-2abe-4fbc-844a-8e81f2142492

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_1c.hex_3f.Thm_Formalism_MainNotions_Gaps_LevGap_mem_underPl_pullPl_iff
import Theorems.hex_00.hex_ac.Thm_Formalism_MainNotions_Gaps_LevGap_T_split_E
import Theorems.hex_bd.hex_a3.Thm_Formalism_MainNotions_Gaps_LevGap_bijective_Psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution : FactTau := by
  intro R H T pz piG h w hw
  have hb := bijective_Psi H T h.T_prime (T_split_E H T pz h.pz_norm h.pz_cong h.T_prime) w hw
  refine ⟨(Equiv.ofBijective _ hb).symm, fun v x => ?_⟩
  rw [← mem_underPl_pullPl_iff]
  have hv := (Equiv.ofBijective _ hb).apply_symm_apply v
  conv_lhs => rw [← hv]
  rfl
end Formalism.MainNotions.Gaps.LevGap
