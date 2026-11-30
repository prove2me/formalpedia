-- Prove2me | solution 1 for PI.PoleLengthCount.ord_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:32:11.047731+00:00
-- url     : https://prove2.me/submissions/038cabd7-f71a-418c-a91b-0ff5ba1bbeff

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_2d.hex_f8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_add
import Theorems.hex_26.hex_f4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
variable {Q}
namespace PI.PoleLengthCount
theorem _root_.solution (hC : Q.InCurve) (ζ : PtsG G la) {ι : Type*} (s : Finset ι) (f : ι → OsK X la G.w)
    (h : ∀ i ∈ s, 0 ≤ ord (unifO X la G.N) ζ (f i)) : 0 ≤ ord (unifO X la G.N) ζ (∑ i ∈ s, f i) := by
  classical
  have := isDVRAt_of_curve Q hC ζ
  have hU := isUnif_of_curve Q hC
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ord_zero ζ hU]; exact le_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
      (ord_add ζ hU _ _)
end PI.PoleLengthCount
