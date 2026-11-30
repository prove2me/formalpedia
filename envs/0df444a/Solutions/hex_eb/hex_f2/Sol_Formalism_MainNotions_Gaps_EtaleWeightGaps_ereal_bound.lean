-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.ereal_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:25:06.585758+00:00
-- url     : https://prove2.me/submissions/419930d9-e39c-4335-849f-f271dccc4f72

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {ep T : ℕ} {v d : EReal} {ν t : ℝ} (hd : d = (ν : EReal)) (hv : (t : EReal) ≤ v) :
    (((ep : ℝ) * (t - (T : ℝ) * ν) : ℝ) : EReal) ≤ (ep : EReal) * (v - (T : EReal) * d) := by
  have h1 : ((t - (T : ℝ) * ν : ℝ) : EReal) ≤ v - (T : EReal) * d := by
    rw [hd, EReal.coe_sub, EReal.coe_mul, EReal.coe_natCast]
    exact EReal.sub_le_sub hv le_rfl
  rw [EReal.coe_mul, EReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast Nat.cast_nonneg ep)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
