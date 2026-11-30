-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.vEt_nonneg_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:43:57.824643+00:00
-- url     : https://prove2.me/submissions/595c8a2f-51d7-4f8a-8d14-271e00809930

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_dd.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfLocalAndSum
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum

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
variable {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {S : Scal B} {c : ℝ} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ} (hB : CombBound G S c nus)
    (Q : LocalPointData G la) (ζ : PtsG G la) : 0 ≤ vEt Q ζ := by
  unfold vEt
  split_ifs with hj
  · exact div_nonneg (EReal.toReal_nonneg ((hB la (Q.y ζ)).1 hj).1) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  · exact le_rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
