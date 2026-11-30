-- Prove2me | solution 1 for PoleLengthBounds.ord_uC_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:15:19.951006+00:00
-- url     : https://prove2.me/submissions/768f9648-ea62-411f-8997-871e05903ce2

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_EqZeroOfOrdTop
import Theorems.hex_8e.hex_4c.Thm_PoleLengthBounds_ord_prod_eq_zero
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_e1.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PoleLengthBounds
theorem _root_.solution {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (hC : Q.InCurve)
    (ζ : PtsG G la) (jj : Fin G.N) (α : Fin (WeightFamilies.dimY D j) → ℕ)
    (h0 : ord (unifO X la G.N) ζ (toOsK X la G.w (wfr G la jj)) = 0) :
    ord (unifO X la G.N) ζ (uC G la jj α) = 0 := by
  have := isDVRAt_of_curve Q hC ζ
  have hU := isUnif_of_curve Q hC
  unfold uC
  refine ord_prod_eq_zero ζ hU _ _ fun i _ => ?_
  rw [ord_pow ζ hU, h0, smul_zero]
end PoleLengthBounds
