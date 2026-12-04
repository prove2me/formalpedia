-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.growth_constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:28.669186+00:00
-- url     : https://prove2.me/submissions/d5a5f7ca-8667-4cac-9afe-5644bb98be5d

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_ce.hex_1d.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_L_nonneg__67505957861e
import Theorems.hex_11.hex_2c.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_Zb_nonneg__9e016c77c117
import Theorems.hex_f1.hex_32.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_lam_nonneg__5de039663a65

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
theorem _root_.solution (large₂ : SizeData₂ D) (B : WeightFamilies.Prov D) : 0 ≤ Formalism.MainNotions.WeightAlgebra.Gc large₂ B (1009 * Zb D large₂) D.host.pde := by
  unfold Formalism.MainNotions.WeightAlgebra.Gc
  have hZ := Zb_nonneg' large₂; have hL := L_nonneg' large₂; have hl := lam_nonneg' D
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ B.KO : ℝ) := by exact_mod_cast Module.finrank_pos
  have hdisc : (1 : ℝ) ≤ |((NumberField.discr B.KO : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero B.KO)
  have hA : 0 ≤ Real.log (Module.finrank ℚ B.KO) + Real.log |((NumberField.discr B.KO : ℤ) : ℝ)| / Module.finrank ℚ B.KO :=
    add_nonneg (Real.log_nonneg hn) (div_nonneg (Real.log_nonneg hdisc) (by linarith))
  have hM := le_max_of_le_left (c := Real.log (Module.finrank ℚ D.host.E) +
    Real.log |((NumberField.discr D.host.E : ℤ) : ℝ)| / Module.finrank ℚ D.host.E) hA
  have hfr : 0 ≤ 2 * (D.R.f : ℝ) * D.R.r := by positivity
  have := mul_nonneg hfr hl
  nlinarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
