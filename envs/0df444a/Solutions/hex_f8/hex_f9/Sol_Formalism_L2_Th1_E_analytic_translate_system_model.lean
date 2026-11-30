-- Prove2me | solution 1 for Formalism.L2.Th1.E.analytic_translate_system_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:11:45.059424+00:00
-- url     : https://prove2.me/submissions/95d58fba-b4ba-407a-b799-d50f9ec79b39

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_01.hex_13.Thm_Formalism_L2_Th1_E_AnaSysW_cc_gW
import Theorems.hex_40.hex_c3.Thm_Formalism_L2_Th1_E_AnaSysW_gW_mem
import Theorems.hex_9c.hex_b7.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_zero_iff
import Theorems.hex_3e.hex_8c.Thm_Formalism_L2_Th1_E_AnaSysW_prod_notMem
import Theorems.hex_9a.hex_d4.Thm_Formalism_L2_Th1_E_AnaSysW_prod_mem
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_83.hex_d1.Thm_Formalism_L2_Th1_E_AnaSys_prod_mem
import Theorems.hex_a1.hex_61.Thm_Formalism_L2_Th1_E_AnaSys_prod_notMem
import Theorems.hex_c8.hex_af.Thm_Formalism_L2_Th1_F_sigmaZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Classical
namespace Formalism.L2.Th1.E
theorem _root_.solution : AnalyticSysW := by
  unfold AnalyticSysW
  intro l _ L ι W hU π hπ
  unfold IsTransSys
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [hπ] at ht
    exact AnaSysW.gW_mem (l := l) (L := L) (ι := ι) (W := W) t ((AnaSysW.ptW_zero_iff hU t).1 ht)
  · intro t ht
    simp only [hπ] at ht
    have htl : t ∉ L.lattice := fun h => ht ((AnaSysW.ptW_zero_iff hU t).2 h)
    rw [AnaSysW.cc_gW (l := l) (L := L) (ι := ι) (W := W) t]
    refine (map_ne_zero ι).mpr ?_
    simp only [F.opU, F.sgStar, zero_add]
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    exact fun h => htl ((F.sigmaZero L t).1 h)
  · intro P Q hQ
    simp only [hπ] at hQ ⊢
    have hQl : Q ∉ L.lattice := fun h => hQ ((AnaSysW.ptW_zero_iff hU Q).2 h)
    by_cases hP : P ∈ L.lattice
    · exact AnaSysW.prod_mem hU P Q hQl hP
    · exact AnaSysW.prod_notMem hU P Q hQl hP
end Formalism.L2.Th1.E
