-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.T_jacobi_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:11:20.830156+00:00
-- url     : https://prove2.me/submissions/1ec0197b-5f58-48f4-9650-c97c02946c88

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_30.hex_fa.Thm_Formalism_MainNotions_Gaps_LevGap_jacobi_neg_eq_one
import Theorems.hex_34.hex_a2.Thm_Formalism_MainNotions_Gaps_LevGap_T_congr
import Theorems.hex_3f.hex_5b.Thm_Formalism_BasicNotions_Host_hypOdd
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
variable {R : Ranks} (H : Host R) (T : ℕ) (pz : 𝓞 H.E)
  (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
  (hcong : (pz - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)})
include hpz hcong
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution : jacobiSym (-(H.d : ℤ)) T = 1 := by
  refine jacobi_neg_eq_one H.d T (H.hypOdd.2.1.odd_of_ne_two H.hypOdd.2.2.2.2) (Dvd.dvd.trans ?_ (T_congr H T pz hpz hcong))
  obtain ⟨c, hc⟩ := H.tower_dvd
  exact ⟨((2 ^ R.e * c * H.q * (H.g 0 * H.g 1) ^ 2 : ℕ) : ℤ), by rw [hc]; push_cast; ring⟩
end Formalism.MainNotions.Gaps.LevGap
