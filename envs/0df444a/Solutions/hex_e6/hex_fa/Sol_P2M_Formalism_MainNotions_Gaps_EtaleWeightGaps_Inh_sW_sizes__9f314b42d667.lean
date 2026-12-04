-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sW_sizes__9f314b42d667
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:46.115739+00:00
-- url     : https://prove2.me/submissions/2badc673-dd8b-4540-bf27-240056030ef5

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_2d.hex_66.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_log_qq_le__b28b4e077c62
import Theorems.hex_1a.hex_6a.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_dF_le_size__fc34a5184a20
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size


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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution {j : ℕ} (w : WeightFamilies.Wt D j) :
    0 ≤ (DF w : ℝ) * Real.log (qq D) ∧ (DF w : ℝ) / 2 * Real.log (qq D) ≤ (DF w : ℝ) * Real.log (qq D) ∧
      (DF w : ℝ) * Real.log (qq D) ≤ (lamStar D + 2 * Real.log D.host.pde) * w.size := by
  obtain ⟨h0, h1⟩ := log_qq_le' D
  have hD : (0 : ℝ) ≤ DF w := Nat.cast_nonneg _
  have hp : 0 ≤ Real.log (D.host.pde : ℝ) := Real.log_nonneg (by exact_mod_cast D.host.pde_prime.one_lt.le)
  have hm : 0 ≤ (DF w : ℝ) * Real.log (qq D) := mul_nonneg hD h0
  refine ⟨hm, by linarith, ?_⟩
  calc (DF w : ℝ) * Real.log (qq D) ≤ w.size * (lamStar D + 2 * Real.log D.host.pde) :=
        mul_le_mul (dF_le_size' w) (by linarith) h0 (by linarith [WeightFamilies.Wt.one_le_size w])
    _ = _ := mul_comm _ _
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
