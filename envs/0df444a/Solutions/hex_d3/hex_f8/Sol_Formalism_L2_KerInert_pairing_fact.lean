-- Prove2me | solution 1 for Formalism.L2.KerInert.pairing_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:43.522989+00:00
-- url     : https://prove2.me/submissions/e77bceeb-4132-436a-b04c-6114122aed0b

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Theorems.hex_5b.hex_f5.Thm_Formalism_L2_KerInert_ie_yy_scale
import Theorems.hex_7b.hex_ac.Thm_Formalism_L2_KerInert_ie_La_scale
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution : PairFact := by
  intro D cc δ p _ N N' L L₁ L' L₁' ⟨s, hs, hs1, hs2⟩ ⟨s', hs', hs1', hs2'⟩
  have hss : Nat.Coprime (s * s') p := Nat.Coprime.mul hs hs'
  refine ⟨fun r b ⟨hli, hb1, hb2⟩ => ⟨hli, fun i => ?_, fun y hy => ?_⟩, fun t ⟨n, hn, hc, hm⟩ => ?_⟩
  · obtain ⟨s0, hc0, hm0⟩ := hb1 i
    refine ⟨(s * s') * s0, Nat.Coprime.mul hss hc0, ?_⟩
    rw [Nat.cast_mul, mul_smul]
    exact ie_yy_scale s s' hs2 hs1' hm0
  · obtain ⟨s1, hc1, c, hcs⟩ := hb2 _ (ie_yy_scale s s' hs1 hs2' hy)
    refine ⟨s1 * (s * s'), Nat.Coprime.mul hc1 hss, c, ?_⟩
    rw [Nat.cast_mul, mul_smul]
    exact hcs
  · have hp : p ≠ 1 := (Fact.out : p.Prime).one_lt.ne'
    have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => hp (Nat.coprime_zero_left p |>.1 (h ▸ hs))
    have hs0' : 0 < s' := Nat.pos_of_ne_zero fun h => hp (Nat.coprime_zero_left p |>.1 (h ▸ hs'))
    refine ⟨(s * s') * n, Nat.mul_pos (Nat.mul_pos hs0 hs0') hn, Nat.Coprime.mul hss hc, ?_⟩
    have h := ie_La_scale cc δ s s' hs2 hs1' hm
    rw [AddSubgroup.mem_comap, DistribMulAction.toAddMonoidHom_apply, ← mul_smul] at h
    exact h
end Formalism.L2.KerInert
